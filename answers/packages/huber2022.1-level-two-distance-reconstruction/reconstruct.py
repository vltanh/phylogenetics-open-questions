"""Reconstruct a reduced unweighted unrooted binary level-at-most-two network.

Input is a pair of square matrices on leaves 0,...,n-1. All internal vertices
of the returned adjacency dictionary are tuples. Raises ValueError if a check
fails. Optional verify=True repeats a forward calculation on the assembled graph.
"""
from itertools import permutations, product
from collections import defaultdict, deque


def rooted_splits(short):
    """Return the non-singleton clusters away from leaf 0."""
    n = len(short)
    g = [[short[0][x] + short[0][y] - short[x][y] for y in range(n)] for x in range(n)]
    # Descending Kruskal sweep may include intermediate tie clusters; the
    # exact filter below accepts only components satisfying both inequalities.
    groups = [{i} for i in range(n)]
    owner = list(range(n))
    clusters = []
    for _, i, j in sorted(((g[i][j], i, j) for i in range(n) for j in range(i)), reverse=True):
        a, b = owner[i], owner[j]
        if a == b:
            continue
        if len(groups[a]) < len(groups[b]):
            a, b = b, a
        for x in groups[b]:
            owner[x] = a
        groups[a].update(groups[b])
        groups[b].clear()
        A = groups[a]
        if 0 in A:
            continue
        x0 = next(iter(A))
        B = [z for z in range(n) if owner[z] != a]
        if any(g[x][z] != g[x0][z] for x in A for z in B):
            continue
        lower = min(g[x][y] for x in A for y in A)
        upper = max(g[x0][z] + g[x0][w] - g[z][w] + 2 for z in B for w in B)
        if lower >= upper:
            clusters.append(frozenset(A))
    return clusters


def edge(graph, a, b):
    graph[a].add(b)
    graph[b].add(a)


def path_components(tips, short):
    neighbors = {a: [b for b in tips if a != b and short[a, b] == 3] for a in tips}
    if any(len(ns) > 2 for ns in neighbors.values()):
        return None
    seen = set()
    components = []
    for start in tips:
        if start in seen or len(neighbors[start]) == 2:
            continue
        seq = []
        x = start
        while True:
            seq.append(x)
            seen.add(x)
            rest = [y for y in neighbors[x] if y not in seen]
            if not rest:
                break
            x = rest[0]
        components.append(tuple(seq))
    return components if len(seen) == len(tips) and len(components) <= 4 else None


def candidates(tips, short, step):
    socket = (step, "socket")
    if len(tips) == 2:
        G = defaultdict(set)
        for x in tips:
            edge(G, x, socket)
        yield G, socket
    components = path_components(tips, short)
    if not components:
        return
    def port(x):
        return (step, "p", x)
    if len(components) == 1:
        G = defaultdict(set)
        previous = socket
        for x in components[0]:
            edge(G, x, port(x))
            edge(G, previous, port(x))
            previous = port(x)
        edge(G, previous, socket)
        yield G, socket
    # Slot 0 and 1 run before and after the socket on the first side.
    # Slots 2 and 3 are the remaining complete sides.
    P, Q = (step, "P"), (step, "Q")
    k = len(components)
    for positions in permutations(range(4), k):
        for flips in product(*(range(1 + (len(c) > 1)) for c in components)):
            slots = [()] * 4
            for c, pos, flip in zip(components, positions, flips):
                slots[pos] = c[::-1] if flip else c
            if not slots[2] and not slots[3]:
                continue  # Two direct pole-to-pole edges would be parallel.
            G = defaultdict(set)
            for x in tips:
                edge(G, x, port(x))
            for side in ([port(x) for x in slots[0]] + [socket] + [port(x) for x in slots[1]],
                         [port(x) for x in slots[2]], [port(x) for x in slots[3]]):
                previous = P
                for v in side:
                    edge(G, previous, v)
                    previous = v
                edge(G, previous, Q)
            yield G, socket


def path_extrema(graph, starts):
    """All simple path lengths' extrema from each requested start.

    Iterative DFS. Used only inside one candidate gadget by reconstruction.
    Each vertex of such a gadget is reached on at most four simple paths.
    """
    low, high = {}, {}
    for s in starts:
        stack = [(s, iter(graph[s]))]
        used = {s}
        low[s, s] = high[s, s] = 0
        while stack:
            v, it = stack[-1]
            for w in it:
                if w in used:
                    continue
                length = len(stack)
                key = s, w
                low[key] = min(low.get(key, length), length)
                high[key] = max(high.get(key, length), length)
                used.add(w)
                stack.append((w, iter(graph[w])))
                break
            else:
                used.remove(v)
                stack.pop()
    return low, high


def accepted(tips, others, short, long, step):
    for G, socket in candidates(tips, short, step):
        data = path_extrema(G, tips)
        profiles = []
        for D, local in zip((short, long), data):
            if any(D[x,y] != local[x,y] for x in tips for y in tips):
                break
            a = tips[0]
            residual = {z: D[a,z] - local[a,socket] for z in others}
            if min(residual.values()) < 1 or any(
                    D[x,z] != local[x,socket] + residual[z] for x in tips for z in others):
                break
            profiles.append(residual)
        if len(profiles) == 2:
            return G, socket, profiles
    raise ValueError("no matching pendant gadget")


def reconstruct(shortest, longest, verify=False):
    n = len(shortest)
    if n < 2 or len(longest) != n:
        raise ValueError("at least two equally indexed taxa are required")
    for matrix in (shortest, longest):
        if any(len(row) != n for row in matrix):
            raise ValueError("matrix is not square")
        if any(type(v) is not int for row in matrix for v in row):
            raise ValueError("distance entries must be integers")
        if any(matrix[x][x] != 0 for x in range(n)) or any(
                not 1 <= matrix[x][y] == matrix[y][x] <= 6*n-11
                for x in range(n) for y in range(x)):
            raise ValueError("invalid distance, symmetry or diagonal")
    clusters = rooted_splits(shortest)
    short, long = ({(x,y): D[x][y] for x in range(n) for y in range(n)}
                   for D in (shortest, longest))
    active = set(range(n))
    owner = list(range(n))
    record = []
    for step, A in enumerate(clusters, n):
        tips = sorted({owner[x] for x in A})
        others = active.difference(tips)
        if len(tips) < 2 or not others:
            raise ValueError("invalid bridge hierarchy")
        G, socket, profiles = accepted(tips, others, short, long, step)
        for D, residual in zip((short, long), profiles):
            for x in tips:
                for z in active:
                    D.pop((x,z), None)
                    D.pop((z,x), None)
            D[step,step] = 0
            for z in others:
                D[step,z] = D[z,step] = residual[z]
        active.difference_update(tips)
        active.add(step)
        for x in A:
            owner[x] = step
        record.append((step, G, socket))
    if len(active) != 2:
        raise ValueError("bridge skeleton did not reduce to an edge")
    a,b = active
    if short[a,b] != 1 or long[a,b] != 1:
        raise ValueError("remaining pair is not a single edge")
    result = defaultdict(set)
    edge(result, a,b)
    for z,G,socket in reversed(record):
        neighbor, = result.pop(z)
        result[neighbor].remove(z)
        for v, ns in G.items():
            result[v].update(ns)
        edge(result, socket, neighbor)
    # Every accepted reduction already checks all entries involving its tips,
    # and all outside pairs persist. Optional direct graph check uses the
    # block tree to avoid enumerating combinations of paths in serial blobs.
    if verify:
        check = matrix_by_blocks(result, list(range(n)))
        if check != (shortest, longest):
            raise ValueError("returned graph does not induce the input")
    return dict(result)


def matrix_by_blocks(graph, taxa):
    """Optional independent forward evaluation, using local blocks and bridges.

    The input graph must be a reduced binary level-two network. This routine
    uses NetworkX for biconnected components, then adds, along the
    block-cut tree, independently minimized or maximized path lengths.
    """
    import networkx as nx
    G = nx.Graph(graph)
    incidence = defaultdict(list)
    weights = {}
    for k, edges in enumerate(nx.biconnected_component_edges(G)):
        local = defaultdict(set)
        for u,v in edges:
            edge(local,u,v)
        for v in local:
            incidence[v].append(k)
        weights[k] = (local, *path_extrema(local, local))
    ans = [[[0] * len(taxa) for _ in taxa] for _ in range(2)]
    for i,s in enumerate(taxa):
        costs = {s:(0,0)}
        jobs = deque([(s,None)])
        while jobs:
            v,parent = jobs.popleft()
            for k in incidence[v]:
                if k == parent:
                    continue
                local, low, high = weights[k]
                for w in local:
                    if w != v:
                        costs[w] = (costs[v][0] + low[v,w], costs[v][1] + high[v,w])
                        jobs.append((w,k))
        for j,t in enumerate(taxa):
            ans[0][i][j], ans[1][i][j] = costs[t]
    return tuple(ans)
