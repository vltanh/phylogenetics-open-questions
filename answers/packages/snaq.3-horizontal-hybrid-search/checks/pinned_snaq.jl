using PhyloNetworks, SNaQ, Test, Random
include(joinpath(@__DIR__,"..","horizontal.jl"))
using .HorizontalSearch

six_taxa(l, r) = readnewick("(O:1,(A:1,((X:1,Y:1):0.7)#H1:$l::0.4):0.6,(B:1,(C:1,#H1:$r::0.6):0.5):0.3);")
taxa = ["O", "A", "B", "C", "X", "Y"]
quartets = [(taxa[a], taxa[b], taxa[c], taxa[d])
            for a in 1:3 for b in a+1:4 for c in b+1:5 for d in c+1:6]
rows = SNaQ.DataFrame(t1=first.(quartets), t2=getindex.(quartets, 2),
                     t3=getindex.(quartets, 3), t4=last.(quartets),
                     CF1234=fill(1/3, 15), CF1324=fill(1/3, 15), CF1423=fill(1/3, 15))
data = readtableCF(rows)
topologyQpseudolik!(six_taxa(0.4, 0.6), data)
for q in data.quartet
    q.obsCF[:] = q.qnet.expCF
end
horizontal = six_taxa(0.0, 0.0)
fixed_score = topologyQpseudolik!(horizontal, data)
stock = topologymaxQpseudolik!(horizontal, data)
stock_score = loglik(stock)
stock_lengths = [e.length for e in stock.edge if e.hybrid]
@test all(iszero(e.length) for e in horizontal.edge if e.hybrid)
@test fixed_score > 0.01
@test stock_score < fixed_score - 0.01
@test any(>(0.01), stock_lengths)
println((fixed_score=fixed_score, stock_score=stock_score, stock_lengths=stock_lengths))

# A small constrained score search. Free tree lengths and inheritance are
# inserted into each candidate afresh. The actual hybrid arcs are always zero.
small_candidate(t, u, g) = readnewick("(O:1,(A:1,((X:1,Y:1):$u)#H1:0::$g):0.6,(B:1,(C:1,#H1:0::$(1-g)):$t):0.3);")
scores = Float64[]
for t in (0.25, 0.5, 1.0), u in (0.5, 0.7, 1.0), gamma in (0.2, 0.4, 0.6)
    candidate = small_candidate(t, u, gamma)
    @test all(iszero(e.length) for e in candidate.edge if e.hybrid)
    push!(scores, topologyQpseudolik!(candidate, data))
end
@test all(isfinite, scores)
@test minimum(scores) <= fixed_score + 1e-8
@test minimum(scores) > stock_score + 0.01
println((restricted_candidates=length(scores), restricted_minimum=minimum(scores)))

# Enumeration over all independent inheritance bits, including those never
# consulted by a sampled lineage. This bypasses the compiled state recursion.
function enumerated(net,taxa)
    splits = [0 1 2 3; 1 0 3 2; 2 3 0 1; 3 2 1 0]
    labels = Dict(n.name => n.number for n in net.node if n.leaf)
    hybrid = Dict(n.number => i for (i,n) in enumerate(net.hybrid))
    parents = Dict(n.number => [e for e in n.edge if getchild(e) === n] for n in net.node)
    result = zeros(3)
    for draw in 0:(16^net.numhybrids-1)
        coin(j,k) = (draw >> (4*(k-1) + j-1)) & 1
        prob = 1.0
        for (v,index) in hybrid, j in 1:4
            prob *= parents[v][1+coin(j,index)].gamma
        end
        current = [labels[x] for x in taxa]
        for v in Iterators.reverse(net.vec_node)
            for (j,e) in enumerate(parents[v.number])
                inherited = [k for k in 1:4 if current[k] == v.number &&
                             (!v.hybrid || j == 1 + coin(k,hybrid[v.number]))]
                counts = zeros(3)
                for a in inherited, b in inherited
                    a < b && (counts[splits[a,b]] += 1)
                end
                n = sum(counts)
                if n > 0
                    unchanged = exp(-e.length * n)
                    result .+= prob * (1-unchanged) .* (counts ./ n)
                    prob *= unchanged
                end
                current[inherited] .= getparent(e).number
            end
        end
        @assert length(unique(current)) == 1
        result .+= prob/3
    end
    result
end

function synthetic(labels)
    n = length(labels)
    q = [(labels[i], labels[j], labels[k], labels[l]) for i in 1:n-3 for j in i+1:n-2
         for k in j+1:n-1 for l in k+1:n]
    values = fill(1/3,length(q))
    readtableCF(SNaQ.DataFrame(t1=first.(q),t2=getindex.(q,2),t3=getindex.(q,3),
                               t4=last.(q),CF1234=values,CF1324=values,CF1423=values))
end

function compare_brute(p,d)
    values = expected!(p)
    for (value,q) in zip(values,d.quartet)
        @test collect(value) ≈ enumerated(p.network,q.taxon) atol=1e-12
        @test sum(value) ≈ 1
        @test all(>(0.0),value)
    end
end

function additional_examples()
    bad = readnewick("(O:1,(A:1,((X:1,Y:1):0.7)#H1:0::0.4):0.6,(B:1,#H1:0::0.6):0.5);")
    data_bad = synthetic(["O","A","X","Y","B"])
    p = prepare(bad,data_bad)
    compare_brute(p,data_bad)
    @test all(e -> e.length == 0.0, filter(e -> e.hybrid,p.network.edge))
    @test all(e -> e.length > 0.0, filter(e -> !e.hybrid,p.network.edge))
    @test isnothing(prepare(bad,data_bad;outgroup="A"))
    @test !isnothing(prepare(bad,data_bad;outgroup="A",chronological=false))

    nested = readnewick("(O:1,(A:1,(((P:1,((X:1,Y:1):0.7)#H2:0.1::0.4):0.6," *
                        "(Q:1,(R:1,#H2:0.1::0.6):0.5):0.3):0.7)#H1:0.2::0.4):0.6," *
                        "(B:1,(C:1,#H1:0.3::0.6):0.5):0.3);")
    data_nested = synthetic(["O","A","B","C","X","Y","P"])
    for restricted in (false,true)
        p = prepare(nested,data_nested;restricted)
        @test p.network.numhybrids == 2
        compare_brute(p,data_nested)
        for g in (0.0,0.5,1.0)
            x = parameters(p)
            x[length(p.lengths)+1:end] .= g
            evaluate!(p,x)
            compare_brute(p,data_nested)
        end
    end
    twins = readnewick("((A:1,(B:1)#H1:0::0.4):0.6,#H1:0::0.6," *
                       "((C:1,(D:1)#H2:0::0.4):0.6,#H2:0::0.6):0.8);")
    data_twins = synthetic(["A","B","C","D"])
    @test isnothing(prepare(twins,data_twins))
    compare_brute(prepare(twins,data_twins;chronological=false),data_twins)
end

function compare_snaq(net,data,restricted)
    p = prepare(net,data;restricted)
    reference = topologyQpseudolik!(deepcopy(net),data)
    result = evaluate!(p)
    @test result ≈ reference atol=1e-9
    for (value,q) in zip(expected!(p),data.quartet)
        @test collect(value) ≈ q.qnet.expCF atol=1e-12
    end
end

function check_constraint(plan,x,d)
    @test plan.restricted && isfinite(d)
    @test all(e -> e.hybrid ? iszero(e.length) : e.length > 0, plan.network.edge)
    @test all(!plan.network.edge[j].hybrid for j in plan.lengths)
    @test length(x) == length(plan.lengths)+length(plan.gamma)
end

function search_checks(data,base)
    tree = readnewick("(O:1,(A:1,(X:1,Y:1):0.7):0.6,(B:1,C:1):0.3);")
    compare_snaq(tree,data,true)
    compare_snaq(base,data,true)
    compare_snaq(six_taxa(0.4,0.6),data,false)
    for t in (0.25,0.5), u in (0.5,0.7), gamma in (0.2,0.4,0.6)
        compare_snaq(small_candidate(t,u,gamma),data,true)
    end

    constrained = prepare(six_taxa(0.4,0.6),data)
    x = parameters(constrained)
    for e in constrained.network.edge
        e.hybrid && SNaQ.setLength!(e,1.0)
    end
    check_constraint(constrained,x,evaluate!(constrained,x))
    @test isnothing(prepare(base,data;outgroup="A"))
    @test !isnothing(prepare(base,data;outgroup="O"))
    @test_throws DimensionMismatch evaluate!(constrained,vcat(x,0.5))
    @test_throws ArgumentError evaluate!(constrained,vcat(x[1:end-1],1.1))
    @test_throws ArgumentError grid_search([base],data,[],[0.5])
    @test_throws ArgumentError grid_search([base],data,[0.5],[1.1])
    @test_throws ArgumentError grid_search([base],data,[0.5],[0.3];outgroup="A")

    Random.seed!(2)
    result = horizontal_search(tree,data;hmax=1, maxeval=180,inspect=check_constraint)
    @test first(result.history).move === :add
    @test first(result.history).state === :accepted
    @test any(t -> t.move === :CHdir && t.state in (:accepted,:rejected), result.history)
    @test result.best.network.numhybrids == 1
    @test all(e -> !e.hybrid || iszero(e.length),result.best.network.edge)
    @test HorizontalSearch.horizontal(result.best.network)
    readback = prepare(readnewick(writenewick(result.best.network)),data)
    @test evaluate!(readback) ≈ result.best.score atol=1e-8
    @test tree.numhybrids == 0
    println((moves=[(t.move,t.state) for t in result.history], best=result.best.score))

    on, off = prepare(base,data), prepare(base,data;restricted=false)
    a = fit!(on;inspect=check_constraint)
    b = fit!(off)
    @test a.score < a.initial
    @test b.score < b.initial
    @test b.dimensions == a.dimensions + 2
    @test any(e -> e.hybrid && e.length > 0, b.network.edge)
    @test a.score ≈ topologyQpseudolik!(deepcopy(a.network),data) atol=1e-8
    println((restricted=(a.score,a.calls,a.dimensions), free=(b.score,b.calls,b.dimensions)))

    lengths, gamma, control = [0.25,0.8],[0.3,0.7],[0.0,0.5]
    ga = grid_search([base],data,lengths,gamma)
    gb = HorizontalSearch.grid!(off,lengths,gamma,control)
    @test gb.evaluations == 4 * ga.evaluations
    @test gb.score ≤ ga.score + 1e-10
    @test ga.score ≈ evaluate!(prepare(ga.network,data)) atol=1e-10
    @test all(e -> !e.hybrid || iszero(e.length),ga.network.edge)
    gt = grid_search([tree],data,lengths,gamma)
    gu = grid_search([base,tree],data,lengths,gamma)
    @test gu.evaluations == ga.evaluations + gt.evaluations
    @test gu.score == min(ga.score,gt.score)
    println((restricted_grid=(ga.score,ga.evaluations), free_grid=(gb.score,gb.evaluations)))
end

# Compare the same objective compiler and optimizer with hybrid lengths
# fixed or free. JIT compilation, preparation and reference checks are outside
# the timed interval. Each repeat restores exactly the starting coordinates.
function timings(base,data)
    for restricted in (true,false)
        p = prepare(base,data;restricted)
        x = parameters(p)
        function exercise()
            evaluate!(p,x)
            fit!(p)
        end
        result = exercise()
        batches = Float64[]
        for _ in 1:11
            dt = @elapsed for _ in 1:100
                exercise()
            end
            push!(batches,dt/100)
        end
        println((restricted=restricted, median_ms=1000*sort!(batches)[6],
                 score=result.score, calls=result.calls, dimensions=result.dimensions))
    end
end
@testset "Physical quartet kernels and constrained topology search" begin
    additional_examples()
    search_checks(data,horizontal)
end
"--timing" in ARGS && timings(horizontal,data)
