"""Level-one shortest and level-two multiset reconstruction (unit edge lengths)."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
import sys

# The reduced-core solver is the neighboring project huber2022.1-level-two-distance-reconstruction.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "huber2022.1-level-two-distance-reconstruction"))
from reconstruct import edge, path_components, path_extrema, reconstruct, rooted_splits


def scalar_matrix(matrix, n):
    if len(matrix) != n or any(len(row) != n for row in matrix):
        raise ValueError("inconsistent dimensions")
    for i in range(n):
        for j in range(i+1):
            v = matrix[i][j]
            if type(v) is not int or type(matrix[j][i]) is not int or v < 0 or v != matrix[j][i] or (i == j and v):
                raise ValueError("a symmetric nonnegative integer matrix with zero diagonal is required")


def level_one(short):
    """Return a degree-one/three network from its shortest-distance matrix."""
    n = len(short)
    if not n:
        raise ValueError("empty taxon set")
    scalar_matrix(short, n)
    if n == 1:
        return {0:set()}
    D = {(i,j):short[i][j] for i in range(n) for j in range(n)}
    active = set(range(n))
    owner = list(range(n))
    history = []
    for step, clade in enumerate(rooted_splits(short), n):
        tips = sorted({owner[x] for x in clade})
        if len(tips) < 2:
            raise ValueError("nonbranching clade")
        exterior = active.difference(tips)
        G = defaultdict(set)
        socket = (step,"socket")
        if len(tips) == 2 and D[tips[0],tips[1]] == 2:
            for x in tips:
                edge(G,socket,x)
        else:
            chains = path_components(tips,D)
            if not chains or len(chains) != 1:
                raise ValueError("inconsistent cycle-port adjacency")
            previous = socket
            for x in chains[0]:
                port = (step,x)
                edge(G,previous,port)
                edge(G,port,x)
                previous = port
            edge(G,previous,socket)
        local,_ = path_extrema(G,tips)
        if any(D[x,y] != local[x,y] for x in tips for y in tips):
            raise ValueError("incorrect internal distances")
        a = tips[0]
        residual = {z:D[a,z]-local[a,socket] for z in exterior}
        if min(residual.values()) < 1 or any(D[x,z] != local[x,socket]+residual[z] for x in tips for z in exterior):
            raise ValueError("incorrect cross distances")
        for x in tips:
            for z in active:
                D.pop((x,z),None)
                D.pop((z,x),None)
        D[step,step] = 0
        for z,v in residual.items():
            D[z,step] = D[step,z] = v
        active.difference_update(tips)
        active.add(step)
        for x in clade:
            owner[x] = step
        history.append((step,G,socket))
    if len(active) != 2:
        raise ValueError("invalid skeleton")
    x,y = active
    if D[x,y] != 1:
        raise ValueError("last pair is not a single edge")
    graph = defaultdict(set)
    edge(graph,x,y)
    for z,G,socket in reversed(history):
        neighbor, = graph.pop(z)
        graph[neighbor].remove(z)
        for v,ns in G.items():
            graph[v].update(ns)
        edge(graph,neighbor,socket)
    return dict(graph)


def valuations(total):
    """Return the two exponents, rejecting all primes other than two and three."""
    if type(total) is not int or total < 1:
        raise ValueError("path counts must be positive integers")
    a = (total & -total).bit_length()-1
    rest = total >> a
    b = 0
    while rest % 3 == 0:
        b += 1
        rest //= 3
    if rest != 1:
        raise ValueError("a prime other than two or three divides the path count")
    return a,b


def rank_value(total):
    a,b = valuations(total)
    return a+2*b


def decode_rows(rank):
    """Recover run lengths from the observed depths of all rooted branch points."""
    n = len(rank)
    histories = []
    nodes = {}
    for x in range(n):
        tip_depth = 2*rank[0][x]
        # The doubled metric is 2*rank, so the half-sum directly uses rank.
        meets = [rank[0][x]+rank[0][y]-rank[x][y] for y in range(n)]
        if any(h < 0 or h > min(tip_depth,2*rank[0][y]) for y,h in enumerate(meets)):
            raise ValueError("invalid meeting depth")
        history = {0:0}
        previous = k = traversed = 0
        for h in sorted(set(meets)-{0}):
            w = h-previous
            child = (w-k)%4
            t = (w-k-child)//4
            if child > 2 or t < 0:
                raise ValueError("unrealizable endpoint rank or diamond count")
            key = frozenset(y for y,d in enumerate(meets) if d >= h)
            if nodes.setdefault(key,(child,t)) != (child,t):
                raise ValueError("inconsistent branch labels")
            traversed += t
            history[h] = traversed
            k,previous = child,h
        if k or previous != tip_depth:
            raise ValueError("taxon has positive rank or incorrect depth")
        histories.append(history)
    corrections = []
    for x in range(n):
        row = []
        for y in range(n):
            meet = rank[0][x]+rank[0][y]-rank[x][y]
            hx,hy = histories[x],histories[y]
            if hx[meet] != hy[meet]:
                raise ValueError("inconsistent shared path")
            row.append(hx[2*rank[0][x]] + hy[2*rank[0][y]] - 2*hx[meet])
        corrections.append(row)
    return nodes,corrections


def shore(G,start,blocked):
    seen = {start}
    stack = [start]
    while stack:
        u = stack.pop()
        for v in G[u]:
            if (u == start and v == blocked) or (u == blocked and v == start):
                continue
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return seen


def split_key(A,universe):
    return frozenset(universe-A if 0 in A else A)


@dataclass
class Compressed:
    core: dict
    runs: list  # (first, second, number of diamonds), only positive lengths

    def expand(self):
        G = {v:set(ns) for v,ns in self.core.items()}
        for i,(a,b,t) in enumerate(self.runs):
            G[a].remove(b)
            G[b].remove(a)
            previous = a
            for j in range(t):
                A,P,Q,B = [("diamond",i,j,k) for k in range(4)]
                for v in (A,P,Q,B):
                    G[v] = set()
                for x,y in ((previous,A),(A,P),(A,Q),(P,Q),(P,B),(Q,B)):
                    edge(G,x,y)
                previous = B
            edge(G,previous,b)
        return G


def from_summaries(short,long,rank):
    """Recover a reduced core and binary run lengths from three scalar matrices.

    rank[i][j] is ν₂(M)+2ν₃(M), with M the total number of simple paths.
    This is a reconstruction procedure on promised summary input.
    """
    n = len(short)
    if n == 0:
        raise ValueError("empty taxon set")
    for matrix in (short,long,rank):
        scalar_matrix(matrix,n)
    if n == 1:
        return Compressed({0:set()},[])
    nodes,cost = decode_rows(rank)
    positive = {S:t for S,(_,t) in nodes.items() if t}
    universe = set(range(n))
    low = [[short[x][y]-3*cost[x][y] for y in range(n)] for x in range(n)]
    high = [[long[x][y]-4*cost[x][y] for y in range(n)] for x in range(n)]
    core = reconstruct(low,high)
    located = []
    if positive:
        seen = set()
        for a in core:
            for b in core[a]:
                key = frozenset((a,b))
                if key in seen:
                    continue
                seen.add(key)
                S = shore(core,a,b)
                if b not in S:
                    K = split_key(S.intersection(universe),universe)
                    if K in positive:
                        located.append((a,b,positive.pop(K)))
    if positive:
        raise ValueError("a positive run split is absent from the core")
    return Compressed(core,located)


def from_histograms(matrix, check=False):
    """Use upper triangular {length:positive multiplicity} entries; ignore the lower triangle.

    The optional check compares every complete upper-triangle histogram with
    an independently evaluated path polynomial on the output.
    """
    n = len(matrix)
    if not n or any(len(row) != n for row in matrix):
        raise ValueError("supply a square array of upper-triangle histograms")
    mats = [[[0]*n for _ in range(n)] for _ in range(3)]
    for i in range(n):
        for j in range(i+1,n):
            h = matrix[i][j]
            if not h or any(type(a) is not int or a<=0 or type(c) is not int or c<=0 for a,c in h.items()):
                raise ValueError("positive integral lengths and counts required")
            values = (min(h),max(h),rank_value(sum(h.values())))
            for D,v in zip(mats,values):
                D[i][j] = D[j][i] = v
    ans = from_summaries(*mats)
    if check:
        out = forward_polynomials(ans.expand(),n)
        if any(out[i][j] != matrix[i][j] for i in range(n) for j in range(i+1,n)):
            raise ValueError("input multiplicities or intermediate lengths disagree with realization")
    return ans


def from_occurrences(matrix, check=False):
    """Read each expanded upper-triangle multiset once; entries may be iterators."""
    n = len(matrix)
    if not n or any(len(row)!=n for row in matrix):
        raise ValueError("supply a square array of upper-triangle iterables")
    mats = [[[0]*n for _ in range(n)] for _ in range(3)]
    stored = [[None]*n for _ in range(n)] if check else None
    for i in range(n):
        for j in range(i+1,n):
            m = 0
            low = high = None
            if check:
                stored[i][j] = Counter()
            for v in matrix[i][j]:
                if type(v) is not int or v<=0:
                    raise ValueError("positive integral lengths required")
                m += 1
                low = v if low is None else min(low,v)
                high = v if high is None else max(high,v)
                if check:
                    stored[i][j][v] += 1
            if not m:
                raise ValueError("empty path multiset")
            for D,val in zip(mats,(low,high,rank_value(m))):
                D[i][j] = D[j][i] = val
    result = from_summaries(*mats)
    if check:
        out = forward_polynomials(result.expand(),n)
        if any(out[i][j] != stored[i][j] for i in range(n) for j in range(i+1,n)):
            raise ValueError("incorrect input multiplicities")
    return result


def forward_polynomials(graph,n):
    """Exact full coefficient tables using products along the block-cut tree."""
    import networkx as nx
    G = nx.Graph(graph)
    bags = []
    at = defaultdict(list)
    for nodes in nx.biconnected_components(G):
        k = len(bags)
        local = G.subgraph(nodes)
        bags.append(local)
        for u in local:
            at[u].append(k)
    output = [[None]*n for _ in range(n)]
    for i in range(n):
        dist = {i:Counter({0:1})}
        todo = [(i,None)]
        while todo:
            v,parent = todo.pop()
            for k in at[v]:
                if k == parent:
                    continue
                for w in bags[k]:
                    if w==v:
                        continue
                    c = Counter(len(p)-1 for p in nx.all_simple_paths(bags[k],v,w))
                    h = Counter()
                    for a,p in dist[v].items():
                        for b,q in c.items():
                            h[a+b] += p*q
                    dist[w] = h
                    todo.append((w,k))
        for j in range(n):
            output[i][j] = dict(dist[j])
    return output


def count_quotient(totals):
    """Canonical count-only invariant for an actual level-at-most-two network.

    Nodes are rooted descendant taxon sets. Each record gives (rank, incoming
    run length, unordered theta-side partition). None denotes a parent port
    inside the partition; child ports are labelled by their descendant sets.
    """
    n = len(totals)
    if not n or any(len(row) != n for row in totals):
        raise ValueError("empty or nonsquare count data")
    c = [[0]*n for _ in range(n)]
    b = [[0]*n for _ in range(n)]
    for i in range(n):
        if totals[i][i] != 1:
            raise ValueError("simple diagonal path count must be one")
        for j in range(i):
            if totals[i][j] != totals[j][i]:
                raise ValueError("asymmetric count matrix")
            a,k = valuations(totals[i][j])
            c[i][j] = c[j][i] = a+2*k
            b[i][j] = b[j][i] = k
    nodes,_ = decode_rows(c)
    root = frozenset(range(n))
    nodes[root] = (0,0)
    children = {S:[] for S in nodes}
    for S in nodes:
        if S != root:
            p = min((T for T in nodes if S<T),key=len)
            children[p].append(S)
    summaries = {}
    quotient = {}
    for S in sorted(nodes,key=len):
        k,t = nodes[S]
        C = children[S]
        resident = S.difference(*(d for d in C))
        if k == 0:
            if resident:
                summaries[S] = min(resident),0
            else:
                summaries[S] = summaries[C[0]]
            quotient[S] = k,t,frozenset()
            continue
        if resident or len(C) < 2:
            raise ValueError("positive-rank blob has too few incident bridges")
        if k == 1:
            summaries[S] = summaries[C[0]]
            quotient[S] = k,t,frozenset()
            continue
        # h_i excludes the current node. Every exterior contribution on the
        # path from its parent socket to taxon 0 is independent of child i.
        heights = {d:b[summaries[d][0]][0]-summaries[d][1] for d in C}
        baseline = min(heights.values())
        parent_side = {d for d in C if heights[d] == baseline+1}
        if any(v not in (baseline,baseline+1) for v in heights.values()):
            raise ValueError("inconsistent parent side signature")
        classes = set()
        for f in C:
            x,h = summaries[f]
            group = {f}
            for g in C:
                if f != g:
                    y,j = summaries[g]
                    v = b[x][y]-h-j
                    if v not in (0,1):
                        raise ValueError("inconsistent child side signature")
                    if v:
                        group.add(g)
            if f in parent_side:
                group.add(None)
            classes.add(frozenset(group))
        classes.add(frozenset(parent_side|{None}))
        if len(classes) not in (2,3) or sum(map(len,classes)) != len(C)+1:
            raise ValueError("invalid partition of a theta's ports")
        x,h = summaries[C[0]]
        summaries[S] = x,h+int(C[0] in parent_side)
        quotient[S] = k,t,frozenset(classes)
    return quotient


def counts_from_quotient(quotient):
    """Evaluate path counts from the quotient without choosing port orders."""
    root = max(quotient,key=len)
    taxon = {x:min((S for S in quotient if x in S),key=len) for x in root}
    neighbors = {S:{} for S in quotient}
    for S,(k,t,_) in quotient.items():
        if S != root:
            p = min((T for T in quotient if S<T),key=len)
            neighbors[S][p] = neighbors[p][S] = t
    result = []
    for x in range(len(root)):
        values = {taxon[x]:1}
        jobs = [(taxon[x],None)]
        while jobs:
            u,previous = jobs.pop()
            rank,_,sides = quotient[u]
            for v,t in neighbors[u].items():
                if v == previous:
                    continue
                paths = 1
                if previous is not None and rank == 1:
                    paths = 2
                if previous is not None and rank == 2:
                    p = previous if previous < u else None
                    q = v if v < u else None
                    paths = 3 if any(p in side and q in side for side in sides) else 4
                values[v] = values[u]*paths*(4**t)
                jobs.append((v,u))
        result.append([values[taxon[y]] for y in range(len(root))])
    return result
