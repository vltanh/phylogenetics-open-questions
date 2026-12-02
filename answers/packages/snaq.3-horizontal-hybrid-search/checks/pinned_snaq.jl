using PhyloNetworks, SNaQ, Test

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
