"""Constrained quartet likelihood on level-one SNaQ topologies."""
module HorizontalSearch

using PhyloNetworks, SNaQ

export prepare, parameters, expected!, evaluate!, fit!, grid_search, horizontal_search

const PN = PhyloNetworks
const Row = NTuple{3,Float64}
const UNIFORM = (1/3, 1/3, 1/3)
const State = NTuple{4,Int}

# Positive edge indices denote coalescent exposures. A negative index
# denotes the Bernoulli parameter on the corresponding hybrid edge.
struct Move
    source::Int
    left::Int
    right::Int
    coordinate::Int
end

struct Step
    coordinate::Int
    pairs::Int
    left::Int
    right::Int
    strike::Row
end

struct Plan
    network::PN.HybridNetwork
    root::NTuple{2,Int}
    hybrid::Vector{NTuple{2,Int}}
    lengths::Vector{Int}
    gamma::Vector{Int}
    steps::Vector{Step}
    rows::Vector{Int}
    observed::Vector{Row}
    cache::Vector{Row}
    restricted::Bool
end

function unrooted_copy(input)
    net = deepcopy(input)
    if length(net.node[net.rooti].edge) == 2
        PN.fuseedgesat!(net.rooti, net)
    end
    all(n -> length(n.edge) == (n.leaf ? 1 : 3), net.node) ||
        throw(ArgumentError("expected a binary network"))
    seen = Set{NTuple{2,Int}}()
    for e in net.edge
        p, c = getparent(e).number, getchild(e).number
        (p != c && minmax(p,c) ∉ seen) || throw(ArgumentError("loop or parallel edge"))
        push!(seen, minmax(p,c))
    end
    net
end

# Chronological feasibility for a fixed root. Contract equal-age endpoints,
# then check the ordinary arcs in the quotient by topological sorting.
function horizontal(net)
    idx = IdDict(n => j for (j,n) in enumerate(net.node))
    classes = collect(eachindex(net.node))
    function leader(i)
        while classes[i] != i
            classes[i] = classes[classes[i]]
            i = classes[i]
        end
        i
    end
    ends(e) = (leader(idx[getparent(e)]), leader(idx[getchild(e)]))
    for e in net.edge
        e.hybrid || continue
        a,b = ends(e)
        classes[a] = b
    end
    sons = [Int[] for _ in classes]
    pending = zeros(Int,length(classes))
    for e in net.edge
        e.hybrid && continue
        a,b = ends(e)
        push!(sons[a],b)
        pending[b] += 1
    end
    queue = findall(iszero,pending)
    while !isempty(queue)
        for v in sons[pop!(queue)]
            pending[v] -= 1
            pending[v] == 0 && push!(queue,v)
        end
    end
    all(iszero, pending)
end

function root_candidate(net, chronological, outgroup)
    for (i,e) in enumerate(net.edge)
        e.hybrid && continue
        if !isnothing(outgroup) && !any(n -> n.leaf && n.name == outgroup, e.node)
            continue
        end
        candidate = deepcopy(net)
        try
            PN.rootonedge!(candidate, i; index=true)
            PN.preorder!(candidate)
        catch err
            err isa PN.RootMismatch || rethrow()
            continue
        end
        chronological && !horizontal(candidate) && continue
        PN.getlevel(candidate, false, true) ≤ 1 ||
            throw(ArgumentError("expected a level-one network"))
        return candidate
    end
    nothing
end

# Backward order. Split root portions are last. In a free fit the two
# negative position indices temporarily hold lineages on the incoming arcs.
function operations(net, restricted)
    ids = IdDict(n => i for (i,n) in enumerate(net.node))
    edge = IdDict(e => i for (i,e) in enumerate(net.edge))
    parent(i) = ids[getparent(net.edge[i])]
    ops, final = Move[], Move[]
    hybrid = NTuple{2,Int}[]
    for v in Iterators.reverse(net.vec_node)
        j = ids[v]
        j == net.rooti && continue
        incoming = [edge[e] for e in v.edge if getchild(e) === v]
        if v.hybrid
            length(incoming) == 2 && all(i -> net.edge[i].hybrid, incoming) ||
                error("expected two marked parents")
            a,b = incoming
            push!(hybrid,(a,b))
            if restricted
                push!(ops,Move(j,parent(a),parent(b),-a))
            else
                push!(ops,Move(j,-a,-b,-a),Move(-a,parent(a),0,a),Move(-b,parent(b),0,b))
            end
        else
            i = only(incoming)
            net.edge[i].hybrid && error("a marked arc must end at a hybrid")
            push!(parent(i) == net.rooti ? final : ops, Move(j,parent(i),0,i))
        end
    end
    length(final) == 2 || error("a split ordinary root edge is required")
    append!(ops,final)
    ops, (final[1].coordinate,final[2].coordinate), hybrid
end

# Equal suffixes share one continuation. An unresolved lineage is tracked
# solely by its current node. After a first coalescence the split is known.
function circuit(ops, sampled)
    steps = Step[]
    memo = Dict{Tuple{Int,State},Int}()
    push!(steps, Step(0,0,0,0,UNIFORM))
    function walk(i::Int, p::State)::Int
        while i ≤ length(ops) && ops[i].source ∉ p
            i += 1
        end
        i > length(ops) && return 1
        key = (i,p)
        haskey(memo,key) && return memo[key]
        op = ops[i]
        if op.coordinate < 0
            k = findfirst(==(op.source),p)
            a = walk(i, Base.setindex(p,op.left,k))
            b = walk(i, Base.setindex(p,op.right,k))
            if a == b
                result = a
            else
                push!(steps, Step(op.coordinate,0,a,b,UNIFORM))
                result = length(steps)
            end
        else
            k = count(==(op.source),p)
            q = ntuple(j -> p[j] == op.source ? op.left : p[j], 4)
            a = walk(i+1,q)
            if k == 1 || (k ≥ 3 && a == 1)
                result = a
            else
                # XOR on zero-based labels gives the same index for a
                # pair and its complement (12|34, 13|24, 14|23).
                if k == 2
                    first = findfirst(==(op.source),p) - 1
                    last = findlast(==(op.source),p) - 1
                    hit = ntuple(j -> j == xor(first,last) ? 1.0 : 0.0, 3)
                else
                    hit = UNIFORM
                end
                push!(steps, Step(op.coordinate,binomial(k,2),a,0,hit))
                result = length(steps)
            end
        end
        memo[key] = result
        result
    end
    rows = [walk(1,p) for p in sampled]
    steps, rows
end

function assign_gamma!(net, a, b, g)
    x, y = net.edge[a], net.edge[b]
    x.gamma, y.gamma = g, 1.0 - g
    x.ismajor, y.ismajor = g ≥ 0.5, g < 0.5
end

"""
    prepare(net, data; chronological=true, outgroup=nothing, restricted=true)

Compile a physical quartet fit from a PhyloNetworks network and SNaQ DataCF.
Return nothing for an inadmissible topology. A restricted plan fixes every
incoming length to zero. The free plan provides a control for comparisons.
"""
function prepare(input, data; chronological=true, outgroup=nothing, restricted=true)
    isempty(data.repSpecies) || throw(ArgumentError("use one lineage per sampled species"))
    network = root_candidate(unrooted_copy(input), chronological, outgroup)
    isnothing(network) && return nothing
    net = network
    PN.assignhybridnames!(net)
    tips = Dict(n.name => i for (i,n) in enumerate(net.node) if n.leaf)
    length(tips) == count(n -> n.leaf, net.node) ||
        throw(ArgumentError("distinct taxon names required"))
    sampled, observed = State[], Row[]
    for q in data.quartet
        q.sampled || continue
        length(unique(q.taxon)) == 4 && all(s -> haskey(tips,s),q.taxon) ||
            throw(ArgumentError("unknown or repeated quartet taxon"))
        all(c -> isfinite(c) && c ≥ 0.0, q.obsCF) && isapprox(sum(q.obsCF),1.0) ||
            throw(ArgumentError("a quartet row must be a probability vector"))
        push!(sampled,ntuple(j -> tips[q.taxon[j]],4))
        push!(observed,Tuple(q.obsCF))
    end
    isempty(sampled) && throw(ArgumentError("at least one sampled quartet is required"))
    ops, root, hybrid = operations(net, restricted)
    for (i,e) in enumerate(net.edge)
        if restricted && e.hybrid
            SNaQ.setLength!(e,0.0)
        else
            t = e.length
            isfinite(t) && t ≤ (i in root ? 5.0 : 10.0) || throw(ArgumentError("non-finite or excessive initial length"))
            SNaQ.setLength!(e, t < 0 ? (i in root ? 0.5 : 1.0) : t)
        end
    end
    for (a,b) in hybrid
        g = net.edge[a].gamma
        assign_gamma!(net,a,b,0 ≤ g ≤ 1 ? g : 0.5)
    end
    steps, rows = circuit(ops, sampled)
    lengths = sort!(unique([s.coordinate in root ? root[1] : s.coordinate
                            for s in steps if s.coordinate > 0]))
    gamma = sort!(unique([-s.coordinate for s in steps if s.coordinate < 0]))
    Plan(net,root,hybrid,lengths,gamma,steps,rows,observed,fill(UNIFORM,length(steps)),restricted)
end

"""Lengths participating in collisions followed by active inheritance coordinates."""
function parameters(p::Plan)
    edge = p.network.edge
    vcat(Float64[i == p.root[1] ? edge[i].length + edge[p.root[2]].length : edge[i].length
                 for i in p.lengths], Float64[edge[i].gamma for i in p.gamma])
end

function install!(p::Plan, x)
    m = length(p.lengths)
    length(x) == m + length(p.gamma) || throw(DimensionMismatch("unexpected parameter count"))
    e = p.network.edge
    for (j,i) in enumerate(p.lengths)
        t = x[j]
        0 ≤ t ≤ 10 || throw(ArgumentError("length outside [0,10]"))
        if i == p.root[1]
            for k in p.root
                SNaQ.setLength!(e[k],t/2)
            end
        else
            SNaQ.setLength!(e[i],t)
        end
    end
    for (a,b) in p.hybrid
        if p.restricted
            SNaQ.setLength!(e[a],0.0)
            SNaQ.setLength!(e[b],0.0)
        end
        j = findfirst(==(a), p.gamma)
        if !isnothing(j)
            g = x[m+j]
            0 ≤ g ≤ 1 || throw(ArgumentError("inheritance outside [0,1]"))
            assign_gamma!(p.network,a,b,g)
        end
    end
end

function compute!(p::Plan, x)
    install!(p,x)
    values = p.cache
    for (j,s) in enumerate(p.steps)
        j == 1 && continue
        left = values[s.left]
        if s.coordinate < 0
            g = p.network.edge[-s.coordinate].gamma
            right = values[s.right]
            values[j] = ntuple(k -> g * left[k] + (1-g) * right[k], 3)
        else
            duration = s.pairs * p.network.edge[s.coordinate].length
            stay, change = exp(-duration), -expm1(-duration)
            values[j] = ntuple(k -> stay * left[k] + change * s.strike[k], 3)
        end
    end
end

"""Quartet probabilities in sampled row order."""
function expected!(p::Plan, x=parameters(p))
    compute!(p,x)
    p.cache[p.rows]
end

"""Evaluate the SNaQ pseudo-deviance and install physical parameters on the plan."""
function evaluate!(p::Plan, x=parameters(p))
    compute!(p,x)
    score = 0.0
    for (row,j) in zip(p.observed,p.rows)
        model = p.cache[j]
        for k in 1:3
            row[k] == 0 && continue
            score += (100 * row[k]) * log(row[k] / model[k])
        end
    end
    isfinite(score) || error("non-finite pseudo-deviance")
    loglik!(p.network,score)
    score
end

function grid!(p::Plan, s, b, c=s)
    # Coordinates with no occurrence in the compiled formula can take any
    # grid value. Place each such coordinate at a grid point on the output.
    for (j,e) in enumerate(p.network.edge)
        t = e.hybrid ? (p.restricted ? 0.0 : first(c)) : first(s)
        SNaQ.setLength!(e, j in p.root ? t/2 : t)
    end
    for (u,v) in p.hybrid
        assign_gamma!(p.network,u,v,first(b))
    end
    point = parameters(p)
    best = copy(point)
    minimum_score, calls = Ref(Inf), Ref(0)
    function visit(k)
        if k > length(point)
            calls[] += 1
            score = evaluate!(p,point)
            if score < minimum_score[]
                minimum_score[] = score
                copyto!(best,point)
            end
            return
        end
        grid = if k > length(p.lengths)
            b
        elseif p.network.edge[p.lengths[k]].hybrid
            c
        else
            s
        end
        for t in grid
            point[k] = t
            visit(k+1)
        end
    end
    visit(1)
    install!(p,best)
    score = minimum_score[]
    loglik!(p.network,score)
    (; network=p.network, score, evaluations=calls[])
end

"""Exhaust the active restricted grid on each admissible topology in a finite list."""
function grid_search(inputs, data, lengths, inheritances; chronological=true, outgroup=nothing)
    s = unique(Float64.(collect(lengths)))
    b = unique(Float64.(collect(inheritances)))
    !isempty(s) && all(t -> 0 < t ≤ 10, s) || throw(ArgumentError("length grid outside (0,10]"))
    !isempty(b) && all(g -> 0 ≤ g ≤ 1, b) || throw(ArgumentError("inheritance grid outside [0,1]"))
    best, total = nothing, 0
    for input in inputs
        p = prepare(input,data;chronological,outgroup)
        isnothing(p) && continue
        trial = grid!(p,s,b)
        total += trial.evaluations
        if isnothing(best) || trial.score < best.score
            best = trial
        end
    end
    isnothing(best) && throw(ArgumentError("no admissible topology"))
    (; network=best.network, score=best.score, evaluations=total)
end

"""Fit active coordinates with the bounded BOBYQA optimizer used by SNaQ."""
function fit!(p::Plan; lower=1e-5, upper=10.0, maxeval=1000, tol=1e-9,
              inspect=(p,x,d) -> nothing)
    0 < lower < upper ≤ 10 || throw(ArgumentError("require 0 < lower < upper ≤ 10"))
    maxeval > 0 && tol > 0 || throw(ArgumentError("invalid optimization limit"))
    for (i,e) in enumerate(p.network.edge)
        e.hybrid && continue
        part = i in p.root ? 0.5 : 1.0
        SNaQ.setLength!(e, clamp(e.length, part*lower, part*upper))
    end
    x = parameters(p)
    lo = [p.network.edge[i].hybrid ? 0.0 : Float64(lower) for i in p.lengths]
    append!(lo,zeros(length(p.gamma)))
    hi = vcat(fill(Float64(upper),length(p.lengths)),ones(length(p.gamma)))
    x = clamp.(x,lo,hi)
    calls = Ref(0)
    function objective(y, grad)
        d = evaluate!(p,y)
        calls[] += 1
        inspect(p,y,d)
        d
    end
    initial = objective(x,nothing)
    value, point, status = initial, x, :CONSTANT
    if !isempty(x)
        backend = SNaQ.NLopt
        opt = backend.Opt(:LN_BOBYQA,length(x))
        backend.lower_bounds!(opt,lo)
        backend.upper_bounds!(opt,hi)
        backend.maxeval!(opt,maxeval)
        backend.ftol_abs!(opt,tol)
        backend.xtol_rel!(opt,tol)
        backend.min_objective!(opt,objective)
        value, point, status = backend.optimize(opt,x)
    end
    score = objective(value ≤ initial ? point : x,nothing)
    (; network=p.network, score, initial, status, calls=calls[], dimensions=length(x))
end

"""
    horizontal_search(net, data; moves, hmax=1, chronological=true, outgroup=nothing)

Run SNaQ topology proposals with a fresh restricted fit per admissible trial.
The initial state must be admissible. Moves use Julia's default RNG. A trial
is accepted on strict score improvement. Supply fit! keywords as needed.
"""
function horizontal_search(input, data; moves=(:add,:MVorigin,:MVtarget,:CHdir,:nni,:delete),
                           hmax=1, chronological=true, outgroup=nothing, retries=10,
                           fit_options...)
    hmax ≥ 0 && retries > 0 || throw(ArgumentError("invalid proposal limit"))
    input.numhybrids ≤ hmax || throw(ArgumentError("initial topology exceeds hmax"))
    plan = prepare(input,data;chronological,outgroup)
    isnothing(plan) && throw(ArgumentError("no admissible starting root"))
    best = fit!(plan;fit_options...)
    history = NamedTuple[]
    for (j,move) in enumerate(moves)
        code = SNaQ.move2int[move]
        h = best.network.numhybrids
        if (move === :add && h == hmax) || (h == 0 && move ∉ (:nni,:add))
            push!(history,(; move,state=:inapplicable))
            continue
        end
        # SNaQ can reparameterize small cycles while preparing moves.
        # Only the topology and initial guesses pass to the physical model.
        base = unrooted_copy(best.network)
        PN.directedges!(base)
        raw = SNaQ.readTopologyUpdate(writenewick(base))
        ok = SNaQ.proposedTop!(code,raw,true,j,retries,zeros(Int,12),zeros(Int,6),false)
        if !ok
            push!(history,(; move,state=:failed))
            continue
        end
        trial = prepare(raw,data;chronological,outgroup)
        if isnothing(trial)
            push!(history,(; move,state=:excluded))
            continue
        end
        candidate = fit!(trial;fit_options...)
        improvement = candidate.score < best.score
        push!(history,(; move,state=improvement ? :accepted : :rejected,
                       score=candidate.score, calls=candidate.calls,
                       dimensions=candidate.dimensions, hybrids=candidate.network.numhybrids))
        improvement && (best = candidate)
    end
    (; best, history)
end

end
