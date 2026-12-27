"""All NNI deltas from a small-to-large sweep, followed by exact sparse updates."""
from heapq import heapify, heappop, heappush

from counter import ForestCounter, rooted


def sorted_edge(a, b):
    return (a, b) if a < b else (b, a)


def internal_edges(graph, taxa):
    return {sorted_edge(u, v) for u, row in graph.items() if u not in taxa
            for v in row if v not in taxa}


def four_roots(graph, edge):
    u, v = edge
    return (*sorted(graph[u] - {v}), *sorted(graph[v] - {u}))


def branch_coloring(graph, taxa, edge):
    colors = {}
    u, v = edge
    x, y, z, t = four_roots(graph, edge)
    for kind, (begin, prev) in enumerate(((x,u),(y,u),(z,v),(t,v))):
        stack = [(begin, prev)]
        while stack:
            a, b = stack.pop()
            if a in taxa:
                colors[taxa[a]] = kind
            else:
                stack.extend((c, a) for c in graph[a] if c != b)
    return colors


def static_count(genes, color):
    """Count three resolutions by the two branch vertices of each quartet."""
    total = [0, 0, 0]
    for gene, taxa in genes:
        if len(taxa) < 4:
            continue
        root = next(u for u in gene if u not in taxa)
        parent, children, order = rooted(gene, root)
        below = {}
        for u in reversed(order):
            below[u] = ([int(color[taxa[u]] == i) for i in range(4)] if u in taxa
                        else [sum(below[v][i] for v in children[u]) for i in range(4)])
        root_mass = below[root]
        for u in order:
            if u in taxa:
                continue
            arms = [below[v] for v in children[u]]
            if u != root:
                arms.append([root_mass[i] - below[u][i] for i in range(4)])
            for split, (a, b, c, d) in enumerate(((0,1,2,3),(0,2,1,3),(0,3,1,2))):
                for l, m, n in ((0,1,2),(0,2,1),(1,2,0)):
                    x, y, z = arms[l], arms[m], arms[n]
                    total[split] += ((x[a]*y[b] + x[b]*y[a])*z[c]*z[d] +
                                     (x[c]*y[d] + x[d]*y[c])*z[a]*z[b])
    assert not any(value % 2 for value in total)
    return tuple(value // 2 for value in total)


def translate_splits(named, values, order):
    """Map pair order on a temporary coloring to the stable quartet order."""
    labels = {a: i for i, a in enumerate(named)}
    out = []
    for j in range(1, 4):
        pair = {labels[order[0]], labels[order[j]]}
        if 0 not in pair:
            pair = set(range(4)) - pair
        slot = next(x for x in pair if x != 0) - 1
        out.append(values[slot])
    return tuple(out)


def initialise(graph, taxa, genes):
    outgroup = min(taxa)
    root = next(iter(graph[outgroup]))
    _, children, order = rooted(graph, root, outgroup)
    size = {}
    heavy = {}
    light = {}
    for u in reversed(order):
        size[u] = 1 if not children[u] else sum(size[v] for v in children[u])
        if children[u]:
            heavy[u], light[u] = sorted(children[u], key=lambda v: (-size[v], v))
    begin = {}
    names = []
    stack = [(root, False)]
    while stack:
        u, finish = stack.pop()
        if not finish:
            begin[u] = len(names)
            if u in taxa:
                names.append(taxa[u])
            else:
                stack.append((u, True))
                stack.extend((v, False) for v in children[u])
    counter = ForestCounter(genes, {name: 0 for name in taxa.values()})
    values = {}

    def fill(u, color):
        i = begin[u]
        for j in range(i, i + size[u]):
            counter.paint(names[j], color)

    stack = [(root, True, False)]
    while stack:
        u, keep, finish = stack.pop()
        if u in taxa:
            if keep:
                counter.paint(taxa[u], 1)
            continue
        h, l = heavy[u], light[u]
        if not finish:
            stack.extend(((u,keep,True),(h,True,False),(l,False,False)))
            continue
        fill(l, 2)
        p = next(v for v in graph[u] if v not in (h, l))
        for child, sibling, keep_color in ((h,l,1),(l,h,2)):
            if child in taxa:
                continue
            sm, big = light[child], heavy[child]
            fill(sm, 3)
            named = (p, big, sibling, sm) if keep_color == 1 else (p, sibling, big, sm)
            e = sorted_edge(u, child)
            values[e] = translate_splits(named, counter.values, four_roots(graph, e))
            fill(sm, keep_color)
        if keep:
            fill(l, 1)
        else:
            fill(u, 0)
    return values, counter.recolors


def swap(graph, edge, choice):
    u, v = edge
    a, b, c, d = four_roots(graph, edge)
    other = c if choice == 1 else d
    graph[u].remove(b)
    graph[b].remove(u)
    graph[v].remove(other)
    graph[other].remove(v)
    graph[u].add(other)
    graph[other].add(u)
    graph[v].add(b)
    graph[b].add(v)


def refine(adjacency, taxa, genes, limit=None, on_move=None):
    graph = {k: set(v) for k, v in adjacency.items()}
    if len(taxa) < 4:
        return graph, 0, 0
    counts, _ = initialise(graph, taxa, genes)
    priority = {}
    heap = []
    version = 0
    steps = 0
    gain = 0

    def register(edge, tally):
        nonlocal version
        version += 1
        delta, alt = max((tally[j]-tally[0], j) for j in (2, 1))
        key = (-delta, edge, alt, version)
        priority[edge] = key
        heappush(heap, key)

    for edge, tally in counts.items():
        register(edge, tally)
    while heap and (limit is None or steps < limit):
        entry = heappop(heap)
        neg, edge, choice, stamp = entry
        if priority.get(edge) != entry:
            continue
        if neg >= 0:
            break
        def neighborhood():
            return {sorted_edge(w, x) for w in edge for x in graph[w] if x not in taxa}
        for old in neighborhood():
            del priority[old]
        swap(graph, edge, choice)
        for new in sorted(neighborhood()):
            register(new, static_count(genes, branch_coloring(graph, taxa, new)))
        steps += 1
        gain -= neg
        if on_move is not None:
            on_move((edge, choice, -neg))
        if len(heap) > 4 * len(priority):
            heap = list(priority.values())
            heapify(heap)
    return graph, steps, gain
