"""Topology constraints for quartet pseudolikelihood on binary level-one networks."""
module ConstrainedSearch

using SNaQ, PhyloNetworks
const PN = PhyloNetworks
export SplitRule, screen, fit_candidates, search_moves

"""Require a partial split in a common witness, forbid it there, or test all or some trees."""
struct SplitRule
    left::Vector{String}
    right::Vector{String}
    mode::Symbol
    function SplitRule(left, right, mode=:require)
        a, b = String[collect(left)...], String[collect(right)...]
        length(a) >= 2 && length(b) >= 2 ||
            throw(ArgumentError("each side needs at least two taxa"))
        allunique(vcat(a,b)) || throw(ArgumentError("taxa must be distinct"))
        mode in (:require, :forbid, :some, :all, :none) ||
            throw(ArgumentError("unsupported display mode"))
        new(a,b,mode)
    end
end

struct Topology
    order::Vector{Int}
    children::Vector{Vector{Tuple{Int,Int}}}
    tip::Vector{BigInt}
    masks::Dict{String,BigInt}
    parents::Vector{Tuple{Int,Int}}
    weights::Vector{Tuple{Float64,Float64}}
end

# Each extra parent arc closes a fundamental cycle in the first-parent tree.
# Mark its endpoints and path through the common ancestor.
function checkcycles(parent, extras)
    seen = BitSet()
    for (v,w) in extras
        path = BitSet()
        i = v
        while i != 0
            push!(path, i)
            i = parent[i]
        end
        j = w
        while j ∉ path
            j in seen && throw(ArgumentError("overlapping cycles"))
            push!(seen, j)
            j = parent[j]
        end
        i = v
        while true
            i in seen && throw(ArgumentError("overlapping cycles"))
            push!(seen,i)
            i == j && break
            i = parent[i]
        end
    end
end

function topology(input)
    net = deepcopy(input)
    PN.directedges!(net)
    n = length(net.node)
    idx = IdDict(v => i for (i,v) in enumerate(net.node))
    incoming = [Int[] for _ in 1:n]
    for (j,e) in enumerate(net.edge)
        push!(incoming[idx[getchild(e)]],j)
    end
    children = [Tuple{Int,Int}[] for _ in 1:n]
    counts = length.(incoming)
    root = net.rooti
    findall(iszero, counts) == [root] || throw(ArgumentError("expected a single root"))
    parent = zeros(Int,n)
    extras = Tuple{Int,Int}[]
    parents = Tuple{Int,Int}[]
    weights = Tuple{Float64,Float64}[]
    tip = fill(big(0),n)
    masks = Dict{String,BigInt}()
    for (v,node) in enumerate(net.node)
        inc = incoming[v]
        if node.leaf
            haskey(masks,node.name) && throw(ArgumentError("duplicate taxon"))
            tip[v] = big(1) << length(masks)
            masks[node.name] = tip[v]
        end
        if v == root
            !node.leaf && !node.hybrid && length(node.edge) in (2,3) ||
                throw(ArgumentError("invalid root"))
            continue
        end
        length(node.edge) == (node.leaf ? 1 : 3) &&
            length(inc) == (node.hybrid ? 2 : 1) ||
            throw(ArgumentError("expected a binary network"))
        a = idx[getparent(net.edge[inc[1]])]
        parent[v] = a
        if node.hybrid
            b = idx[getparent(net.edge[inc[2]])]
            a != b || throw(ArgumentError("parallel arcs"))
            push!(extras, (b,v))
            push!(parents, (net.edge[inc[1]].number, net.edge[inc[2]].number))
            push!(weights, (net.edge[inc[1]].gamma, net.edge[inc[2]].gamma))
            push!(children[a],(v,-length(parents)))
            push!(children[b],(v,length(parents)))
        else
            push!(children[a],(v,0))
        end
    end
    order = Int[]
    queue = [root]
    while !isempty(queue)
        v = pop!(queue)
        push!(order,v)
        for (w,_) in children[v]
            counts[w] -= 1
            counts[w] == 0 && push!(queue,w)
        end
    end
    length(order) == n || throw(ArgumentError("expected an acyclic orientation"))
    checkcycles(parent,extras)
    Topology(reverse(order),children,tip,masks,parents,weights)
end

function masks(t::Topology, rule::SplitRule)
    function block(labels)
        m = big(0)
        for name in labels
            haskey(t.masks,name) || throw(ArgumentError("unknown taxon $name"))
            m |= t.masks[name]
        end
        m
    end
    (block(rule.left),block(rule.right))
end

function below(t::Topology, bit)
    desc = copy(t.tip)
    for v in t.order, (w,k) in t.children[v]
        if k == 0 || (bit(abs(k)) == (k > 0))
            desc[v] |= desc[w]
        end
    end
    desc
end

function displays(desc, (a,b))
    for mask in desc
        u, v = a & mask, b & mask
        ((u == a && iszero(v)) || (v == b && iszero(u))) && return true
    end
    false
end

"""Test constraints by single-switch traversals. Edge numbers identify the two choices."""
function screen(net, rules)
    t = topology(net)
    pairs = [masks(t,rule) for rule in rules]
    h = length(t.parents)
    desc = below(t, _ -> false)
    base = [displays(desc,p) for p in pairs]
    keys = zeros(Int,length(pairs))
    for j in 1:h
        d = below(t, k -> k == j)
        for (i,p) in enumerate(pairs)
            displays(d,p) == base[i] && continue
            iszero(keys[i]) || error("a split changed at two switches")
            keys[i] = j
        end
    end
    forced = zeros(Int,h)
    source = zeros(Int,h)
    conflict = nothing
    for (i,r) in enumerate(rules)
        key = keys[i]
        if r.mode in (:some,:all,:none)
            ok = r.mode === :some ? (base[i] || key > 0) :
                iszero(key) && (base[i] == (r.mode === :all))
            ok || (conflict = (i,i); break)
        else
            flip = (base[i] != (r.mode === :require))
            if key == 0
                flip && (conflict = (i,i); break)
            else
                side = flip ? 2 : 1
                if forced[key] != 0 && forced[key] != side
                    conflict = (source[key],i)
                    break
                end
                forced[key], source[key] = side, i
            end
        end
    end
    ok = isnothing(conflict)
    count = ok ? big(1) << Base.count(iszero,forced) : big(0)
    witness = ok ? [e[max(1,forced[i])] for (i,e) in enumerate(t.parents)] : nothing
    mass = 1.0
    for (j,g) in enumerate(t.weights)
        forced[j] == 0 && continue
        if !all(x -> 0 <= x <= 1,g) || !isapprox(sum(g),1.0)
            mass = missing
            break
        end
        mass *= g[forced[j]]
    end
    (; ok, conflict, count, mass=ok ? mass : 0.0, witness, pairs=t.parents, base, keys)
end

# A deletion can leave the stored root at a taxon. Put it at its neighbour
# before writing Newick, so the taxon is emitted as a leaf.
function internal_root!(net)
    v = net.node[net.rooti]
    if v.leaf
        u = only(w for w in only(v.edge).node if w !== v)
        net.rooti = findfirst(w -> w === u,net.node)
    end
    net
end

function fitone(net, data, rules; after=false, kwargs...)
    empty_in_data, empty_in_net = SNaQ.taxadiff(data,net)
    isempty(empty_in_data) && isempty(empty_in_net) ||
        throw(ArgumentError("candidate and quartet data need the same species"))
    before = after ? nothing : screen(net,rules)
    if !after && !before.ok
        return (;fit=nothing, certificate=before, calls=0)
    end
    fitted = SNaQ.topologymaxQpseudolik!(deepcopy(net),deepcopy(data);kwargs...)
    internal_root!(fitted)
    SNaQ.updateRoot!(fitted,"none")
    cert = screen(fitted,rules)
    after || (cert.ok == before.ok && cert.count == before.count) ||
        error("the constrained topology changed during numerical fitting")
    score = loglik(fitted)
    isfinite(score) || error("nonfinite score")
    fit = cert.ok ? (;network=fitted, score, certificate=cert) : nothing
    (;fit, certificate=cert, calls=1)
end

"""Minimize SNaQ pseudo-deviance over the admissible part of a candidate stream."""
function fit_candidates(candidates, data, rules; after=false, kwargs...)
    best = nothing
    index = 0
    calls = 0
    trace = NamedTuple[]
    for (i,net) in enumerate(candidates)
        trial = fitone(net,data,rules; after,kwargs...)
        calls += trial.calls
        fit = trial.fit
        if fit !== nothing && (best === nothing || fit.score < best.score)
            best, index = fit, i
        end
        push!(trace,(;i, ok=trial.certificate.ok, conflict=trial.certificate.conflict,
                    score=fit === nothing ? nothing : fit.score))
    end
    (;best,index,calls,trace)
end

"""Greedy level-one search with SNaQ proposals and pre-fit constraint screening."""
function search_moves(start, data, rules;
                      moves=(:add,:MVorigin,:MVtarget,:CHdir,:nni,:delete),
                      hmax=1, retries=10, kwargs...)
    retries > 0 && 0 <= start.numhybrids <= hmax ||
        throw(ArgumentError("check hmax, retries and starting topology"))
    best = fitone(start,data,rules;kwargs...).fit
    isnothing(best) && throw(ArgumentError("infeasible starting topology"))
    calls = 1
    trace = NamedTuple[]
    for (j,move) in enumerate(moves)
        code = SNaQ.move2int[move]
        h = best.network.numhybrids
        if (move === :add && h == hmax) || (h == 0 && move ∉ (:nni,:add))
            push!(trace,(;move,state=:inapplicable))
            continue
        end
        raw = SNaQ.readTopologyUpdate(SNaQ.writenewick_level1(best.network))
        if !SNaQ.proposedTop!(code,raw,true,j,retries,zeros(Int,12),zeros(Int,6),false)
            push!(trace,(;move,state=:failed))
            continue
        end
        next = readnewick(SNaQ.writenewick_level1(internal_root!(raw)))
        trial = fitone(next,data,rules;kwargs...)
        calls += trial.calls
        if isnothing(trial.fit)
            push!(trace,(;move,state=:excluded,conflict=trial.certificate.conflict))
            continue
        end
        better = trial.fit.score < best.score
        push!(trace,(;move,state=better ? :accepted : :rejected,score=trial.fit.score))
        better && (best = trial.fit)
    end
    (;best,calls,trace)
end

end
