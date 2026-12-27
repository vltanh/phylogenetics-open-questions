"""Exact distances and pointed edge contexts on finite mixed multigraphs."""

from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations

from edge_support import Network


def link(directed, x, y):
    return (int(directed), x, y) if directed or x <= y else (0, y, x)


def convert(network, semidirected=True):
    """Give taxa consecutive indices in label order, followed by the internal vertices."""
    if type(semidirected) is not bool:
        raise TypeError("semidirected must be Boolean")
    endpoints = set()
    for x, y in network.edges:
        if type(x) is not int or type(y) is not int:
            raise TypeError("vertex names must be integers")
        endpoints.update((x, y))
    if not set(network.taxa) <= endpoints or not network.taxa:
        raise ValueError("taxa must be present")
    if len(set(network.taxa.values())) != len(network.taxa):
        raise ValueError("taxon names must be distinct")
    taxa = tuple(sorted(network.taxa.values()))
    order = tuple(sorted(network.taxa, key=network.taxa.get)) + tuple(sorted(endpoints-network.taxa.keys()))
    numbering = dict(zip(order, range(len(order)), strict=True))
    oriented = defaultdict(deque)
    for x, y in network.hybrid_arcs:
        oriented[link(False, x, y)].append((x, y))
    edges = []
    for x, y in network.edges:
        choices = oriented[link(False, x, y)]
        arrow = bool(choices)
        if arrow:
            x, y = choices.popleft()
        edges.append(link(arrow and semidirected, numbering[x], numbering[y]))
    if any(oriented.values()):
        raise ValueError("the directed multiset must fit the edge multiset")
    return taxa, order, tuple(edges)


def moved(e, mapping):
    flag, u, v = e
    return link(flag, mapping[u], mapping[v])


@dataclass(frozen=True)
class Alignment:
    distance: int
    vertices: tuple
    edge_pairs: tuple


def align(first, second, semidirected=True):
    """Find an optimal taxon-preserving alignment and a matching of edge occurrences.

    The vertex pairs give an injection from the smaller internal set to the
    larger, written in first-to-second order. Edge pairs are zero-based indices
    in the respective input lists. A maximizing witness need not be unique.
    """
    a = convert(first, semidirected)
    b = convert(second, semidirected)
    if a[0] != b[0]:
        raise ValueError("use a common taxon set")
    flipped = len(a[1]) > len(b[1])
    if flipped:
        a, b = b, a
    taxa, names, source = a
    _, other, target = b
    current = {i: i for i in range(len(taxa))}
    free = set(range(len(taxa), len(other)))
    # Schedule vertices with many edges to the already named part first.
    remaining = set(range(len(taxa), len(names)))
    rank = {i: 0 for i in current}
    order = []
    while remaining:
        def priority(v):
            neighbors = [w if u == v else u for _, u, w in source if v in (u, w)]
            return sum(w in rank or w == v for w in neighbors), len(neighbors), -v
        v = max(remaining, key=priority)
        order.append(v)
        rank[v] = len(order)
        remaining.remove(v)
    closing = [[] for _ in range(len(order) + 1)]
    for e in source:
        closing[max(rank[x] for x in e[1:])].append(e)
    available = Counter(target)
    best, witness = -1, {}
    ceiling = min(len(source), len(target))

    def visit(depth, misses):
        nonlocal best, witness
        taken = []
        for e in closing[depth]:
            f = moved(e, current)
            if available[f]:
                taken.append(f)
                available[f] -= 1
            else:
                misses += 1
        if len(source)-misses > best:
            if depth == len(order):
                best, witness = len(source)-misses, current.copy()
            else:
                v = order[depth]
                for j in sorted(free):
                    free.remove(j)
                    current[v] = j
                    visit(depth + 1, misses)
                    del current[v]
                    free.add(j)
                    if best == ceiling:
                        break
        available.update(taken)

    visit(0, 0)
    slots = defaultdict(deque)
    for j, e in enumerate(target):
        slots[e].append(j)

    def pair(x, y):
        return (y, x) if flipped else (x, y)

    vertices = tuple(pair(names[i], other[j]) for i, j in witness.items())
    edges = []
    for i, e in enumerate(source):
        pool = slots[moved(e, witness)]
        if pool:
            edges.append(pair(i, pool.popleft()))
    if len(edges) != best:
        raise ArithmeticError("alignment score and occurrence count disagree")
    return Alignment(max(len(source), len(target)) - best, vertices, tuple(edges))


def distance(first, second, semidirected=True, budget=1):
    """Minimum number of batches, each allowing at most budget losses on either side."""
    if type(budget) is not int or budget < 1:
        raise ValueError("budget must be a positive integer")
    d = align(first, second, semidirected).distance
    return (d + budget - 1) // budget


def _reach(edges, start, radius=None):
    neighbors = defaultdict(set)
    for _, u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    seen, todo = set(start), set(start)
    steps = 0
    while todo and (radius is None or steps < radius):
        todo = {y for x in todo for y in neighbors[x]} - seen
        seen.update(todo)
        steps += 1
    return seen


def _canonical(mark, patch, n):
    """Minimize the pointed incidence list over names within stable color classes."""
    marked = [(1, *mark)] + [(0, *e) for e in patch]
    vertices = {x for t in marked for x in t[2:]}
    inner = sorted(x for x in vertices if x >= n)
    colors = {x: min(x, n) for x in vertices}
    while True:
        incidents = defaultdict(list)
        for flag, directed, x, y in marked:
            incidents[x].append((flag, directed, colors[y]))
            incidents[y].append((flag, -directed, colors[x]))
        features = {x: (colors[x], tuple(sorted(incidents[x]))) for x in inner}
        ranking = {s: n+i for i, s in enumerate(sorted(set(features.values())))}
        updated = {**colors, **{x: ranking[f] for x, f in features.items()}}
        if colors == updated:
            break
        colors = updated
    cells = defaultdict(list)
    for x in inner:
        cells[colors[x]].append(x)
    classes = [cells[c] for c in sorted(cells)]
    assign = {x: x for x in vertices if x < n}

    def optimize(k, start):
        if k == len(classes):
            return moved(mark, assign), tuple(sorted(moved(e, assign) for e in patch))
        items = classes[k]
        stop = start + len(items)
        best = None
        for values in permutations(range(start, stop)):
            assign.update(zip(items, values, strict=True))
            candidate = optimize(k + 1, stop)
            if best is None or candidate < best:
                best = candidate
        return best

    return optimize(0, n)


def contexts(network, radius=1, simple=False, semidirected=True):
    """Return an isomorphism-invariant key for every input edge occurrence.

    Radius None means the whole connected component. At simple=True the
    patch retains just one occurrence of each typed link.
    """
    if radius is not None and (type(radius) is not int or radius < 0):
        raise ValueError("radius must be a nonnegative integer or None")
    if type(simple) is not bool:
        raise TypeError("simple must be Boolean")
    taxa, _, edges = convert(network, semidirected)
    computed = {}
    for e in edges:
        if e in computed:
            continue
        keep = _reach(edges, e[1:], radius)
        patch = tuple(f for f in edges if f[1] in keep and f[2] in keep)
        if simple:
            patch = tuple(set(patch))
        cut = [f for f in edges if f != e]
        sides = frozenset(frozenset(taxa[i] for i in _reach(cut, [x]) if i < len(taxa))
                          for x in e[1:])
        computed[e] = (taxa, sides, _canonical(e, patch, len(taxa)))
    return tuple(computed[e] for e in edges)


def match_edges(reference, sample, **options):
    """Give one maximum matching using equal context keys."""
    ref, other = (contexts(g, **options) for g in (reference, sample))
    if ref[0][0] != other[0][0]:
        raise ValueError("use a common taxon set")
    free = defaultdict(deque)
    for i, key in enumerate(other):
        free[key].append(i)
    return tuple((i, free[key].popleft()) for i, key in enumerate(ref) if free[key])


def bootstrap(reference, weighted, **options):
    """Give every equivalent reference copy the same share of the matched mass."""
    ref = contexts(reference, **options)
    counts = Counter(ref)
    total, sums = Fraction(), Counter()
    for graph, weight in weighted:
        weight = Fraction(weight)
        if weight < 0:
            raise ValueError("use nonnegative weights")
        other = contexts(graph, **options)
        if ref[0][0] != other[0][0]:
            raise ValueError("use a common taxon set")
        for key, value in (counts & Counter(other)).items():
            sums[key] += weight * Fraction(value, counts[key])
        total += weight
    if not total:
        raise ValueError("use positive total weight")
    return tuple(sums[key] / total for key in ref)
