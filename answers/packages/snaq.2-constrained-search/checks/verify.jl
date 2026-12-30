using PhyloNetworks, SNaQ, Random, Test
include(joinpath(@__DIR__,"..","constraints.jl"))
using .ConstrainedSearch

const CS = ConstrainedSearch

function blobtree(h)
    parts = ["((A$i,(X$i)#H$i:0.3::0.3),(C$i,#H$i:0.7::0.7))" for i in 1:h]
    side = foldl((a,b)->"($a,$b)",parts)
    readnewick("(O,$side);")
end

# Independent check using undirected distances with unit edge lengths.
function paths(net)
    ns = net.node
    idx = IdDict(v => i for (i,v) in enumerate(ns))
    leaves = Dict(n.name=>idx[n] for n in ns if n.leaf)
    incoming = [[e for e in v.edge if getchild(e) === v] for v in ns if v.hybrid]
    results = NamedTuple[]
    for pick in Iterators.product(incoming...)
        chosen = [e.number for e in pick]
        w = prod((e.gamma for e in pick);init=1.0)
        n = length(ns)
        d = fill(2n,n,n)
        for i in 1:n
            d[i,i] = 0
        end
        for e in net.edge
            e.hybrid && e.number ∉ chosen && continue
            i,j = idx[getparent(e)], idx[getchild(e)]
            d[i,j] = d[j,i] = 1
        end
        for k in 1:n, j in 1:n, i in 1:n
            d[i,j] = min(d[i,j], d[i,k]+d[k,j])
        end
        push!(results,(; chosen,w,d,leaves))
    end
    results
end

function fourpoint(row, rule)
    dist(u,v) = row.d[row.leaves[u],row.leaves[v]]
    for a in rule.left, b in rule.left, c in rule.right, d in rule.right
        (a == b || c == d) && continue
        dist(a,b)+dist(c,d) < min(dist(a,c)+dist(b,d),dist(a,d)+dist(b,c)) || return false
    end
    true
end

function compare(net, trees, rules)
    observed = screen(net,rules)
    supported = trues(length(trees))
    for r in rules
        column = [fourpoint(t,r) for t in trees]
        if r.mode === :all
            supported .&= all(column)
        elseif r.mode === :some
            supported .&= any(column)
        elseif r.mode === :none
            supported .&= !any(column)
        else
            supported .&= (r.mode === :require ? column : .!column)
        end
    end
    @test observed.ok == any(supported)
    @test observed.count == count(supported)
    @test observed.mass ≈ sum((t.w for t in trees[supported]);init=0.0)
    if observed.ok
        @test any(t -> Set(t.chosen) == Set(observed.witness), trees[supported])
    else
        i,j = observed.conflict
        @test !screen(net, rules[unique([i,j])]).ok
    end
end

function table(taxa; repeat=false)
    rows = [(taxa[a],taxa[b],taxa[c],taxa[d]) for a in eachindex(taxa)
            for b in a+1:length(taxa) for c in b+1:length(taxa) for d in c+1:length(taxa)]
    repeat && push!(rows,(taxa[1],taxa[1],taxa[2],taxa[3]))
    n = length(rows)
    readtableCF(SNaQ.DataFrame(t1=first.(rows), t2=getindex.(rows,2),
        t3=getindex.(rows,3), t4=last.(rows), CF1234=fill(.52,n),
        CF1324=fill(.22,n), CF1423=fill(.26,n)))
end

@testset "Joint display and exclusion" begin
    Random.seed!(171)
    for net in [readnewick("(a,b,(c,(d,e)));"),blobtree(1),blobtree(2),blobtree(3)]
        trees = paths(net)
        species = sort(collect(keys(first(trees).leaves)))
        compare(net,trees,SplitRule[])
        for a in species, b in species, c in species, d in species
            a < b && c < d && a < c && allunique((a,b,c,d)) || continue
            compare(net,trees,[SplitRule([a,b],[c,d])])
        end
        for _ in 1:120
            rules = SplitRule[]
            for k in 1:rand(1:5)
                names = shuffle(species)
                u = rand(2:length(names)-2)
                v = rand(u+2:length(names))
                push!(rules, SplitRule(names[1:u],names[u+1:v],
                                       rand((:all,:some,:require,:forbid,:none))))
            end
            compare(net,trees,rules)
        end
    end
    require(i) = SplitRule(["A$i","X$i"],["O","C$i"])
    opposite(i) = SplitRule(["C$i","X$i"],["O","A$i"])
    net = blobtree(2)
    @test screen(net,[require(1)]).ok
    @test screen(net,[opposite(1)]).ok
    @test !screen(net,[require(1),opposite(1)]).ok
    @test screen(net,[require(1),opposite(2)]).mass ≈ 0.21
    @test screen(blobtree(80),[require(1),opposite(80)]).count == big(2)^78
    @test_throws ArgumentError screen(net,[require(3)])
    @test_throws ArgumentError SplitRule(["A","B"],["B","D"])
    @test_throws ArgumentError screen(readnewick("(a,b,c,d);"),SplitRule[])
    @test_throws ArgumentError screen(readnewick("((a,(x)#H1),(b,(y)#H2),((c,#H1),(d,#H2)));"),SplitRule[])
end

function fitter_trials()
    names = ["O","A","B","C","X","Y"]
    hybrid = readnewick("(O:1,(A:1,((X:1,Y:1):0.7)#H1:0.4::0.4):0.6,(B:1,(C:1,#H1:0.6::0.6):0.5):0.3);")
    tree = readnewick("(O,(A,(X,Y)),(B,C));")
    data = table(names)
    test = SplitRule(["A","X"],["O","B"])
    rules = [test]
    @test screen(hybrid,rules).mass ≈ .4
    @test screen(hybrid,[test,SplitRule(["C","X"],["O","A"])]).conflict == (1,2)
    @test_throws ArgumentError fit_candidates([blobtree(1)],data,rules)
    @test_throws ArgumentError search_moves(tree,data,[SplitRule(test.left,test.right,:forbid)])
    expanded = table(names;repeat=true)
    @test expanded.repSpecies == ["O"]
    m = fit_candidates([tree],expanded,rules)
    @test m.best.network.numtaxa == length(names)
    @test m.best.certificate.ok
    Random.seed!(2)
    search = search_moves(tree,data,rules;moves=repeat([:add,:MVorigin,:MVtarget,:CHdir,:nni,:delete],3))
    @test search.best.certificate.ok
    @test any(row -> row.state == :accepted, search.trace)
    @test search.calls == 1 + count(r -> r.state in (:accepted,:rejected),search.trace)
    # A permutation of the four leaves in the varying part of one tree
    # and one hybrid generates the same ordered input for both methods.
    candidates = HybridNetwork[]
    pool = ["O","A","B","C"]
    for a in pool, b in pool, c in pool, d in pool
        allunique((a,b,c,d)) || continue
        push!(candidates,readnewick("($a,($b,(X,Y)),($c,$d));"))
        push!(candidates,readnewick("($a:1,($b:1,((X:1,Y:1):0.7)#H1:0.4::0.4):0.6,($c:1,($d:1,#H1:0.6::0.6):0.5):0.3);"))
    end
    filter = [test,SplitRule(["B","C"],["O","A"],:all)]
    excluded = [readnewick("(A,(O,(X,Y)),(B,C));")]
    @test fit_candidates(excluded,data,rules).calls == 0
    @test fit_candidates(excluded,data,rules).best === nothing
    function timed(after)
        t = @elapsed result = fit_candidates(candidates,data,filter;after)
        t, result
    end
    timed(true)
    timed(false)
    times = (Float64[],Float64[])
    for i in 1:5
        for after in (isodd(i),iseven(i))
            t,r = timed(after)
            push!(times[1+after],t)
        end
    end
    _, x = timed(false)
    _, y = timed(true)
    @test x.calls < y.calls == length(candidates)
    @test x.index == y.index != 0
    @test x.trace == y.trace
    @test x.best.score == y.best.score
    println((;pre=x.calls,post=y.calls,index=x.index,score=x.best.score,
              premedian=sort(times[1])[3],postmedian=sort(times[2])[3]))
end

@testset "SNaQ fitting" begin
    fitter_trials()
end
