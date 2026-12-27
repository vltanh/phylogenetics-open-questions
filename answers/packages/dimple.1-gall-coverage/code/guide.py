"""Finite simple-component tests for the tree of blobs.

Internal vertices of a generator have integer names in topological order.
Its adjacency includes parallel arc occurrences. A labelled network uses
set-valued adjacency and terminal vertices ("leaf", label).
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations

from gall_coverage import gall, induced


def canonical(root, graph):
    """Exact isomorphism key by cutting and numbering reticulations.

    Replace each incoming reticulation arc by a token for its head. This
    gives a forest of unordered rooted trees. Numbering the reticulations
    prescribes the order of forest roots and the tokens. Minimization
    over all numberings removes the choice. Labels must be comparable.
    """
    indegree = Counter(w for children in graph.values() for w in children)
    joins = [v for v in graph if indegree[v] == 2]

    def encoding(order):
        ids = {v: i for i, v in enumerate(order)}

        def encode(v):
            if not graph[v]:
                return (1, v[1]) if isinstance(v, tuple) and v[0] == "leaf" else (2,)
            children = [(0, ids[w]) if w in ids else encode(w) for w in graph[v]]
            return (3, tuple(sorted(children)))

        return tuple(encode(v) for v in (root,) + order)

    return min(encoding(order) for order in permutations(joins))


def _bridgeless(adjacency):
    """Undirected bridge test distinguishing parallel arc occurrences."""
    neighbors = [[] for _ in adjacency]
    for u, children in enumerate(adjacency):
        for j, v in enumerate(children):
            neighbors[u].append((v, (u, j)))
            neighbors[v].append((u, (u, j)))
    order = {}

    def visit(u, parent):
        order[u] = len(order)
        low = order[u]
        for v, occurrence in neighbors[u]:
            if occurrence == parent:
                continue
            if v in order:
                low = min(low, order[v])
            else:
                below = visit(v, occurrence)
                if below is None or below > order[u]:
                    return None
                low = min(low, below)
        return low

    return visit(0, None) is not None and len(order) == len(adjacency)


def _candidates(rank, tips):
    """Generate parent tables ordered by depth, parents and outdegree."""
    adjacency = [[]]
    depths = [0]
    free = [2]

    def extend(splits, joins, sinks, previous):
        if not (splits or joins or sinks):
            if not any(free) and _bridgeless(adjacency):
                yield tuple(tuple(children) for children in adjacency)
            return
        parents = [v for v, slots in enumerate(free) if slots]
        for arity in (1, 2):
            if (arity == 1 and not splits) or (arity == 2 and not (joins or sinks)):
                continue
            for src in combinations_with_replacement(parents, arity):
                if arity == 2 and src[0] == src[1] and free[src[0]] < 2:
                    continue
                depth = depths[src[-1]] + 1
                if depth < previous[0]:
                    continue
                for slots in ((2,) if arity == 1 else (1, 0)):
                    if (slots == 1 and not joins) or (slots == 0 and not sinks):
                        continue
                    key = (depth, src, slots)
                    if key < previous:
                        continue
                    v = len(adjacency)
                    for u in src:
                        free[u] -= 1
                        adjacency[u].append(v)
                    depths.append(depth)
                    adjacency.append([])
                    free.append(slots)
                    yield from extend(splits - (slots == 2), joins - (slots == 1),
                                      sinks - (slots == 0), key)
                    free.pop()
                    adjacency.pop()
                    depths.pop()
                    for u in src:
                        adjacency[u].pop()
                        free[u] += 1

    yield from extend(rank + tips - 2, rank - tips, tips, (0, (), 2))


@lru_cache(maxsize=None)
def generators(rank):
    """Unlabelled binary generators at a given positive rank."""
    if rank < 1:
        raise ValueError("expected positive rank")
    distinct = {}
    for tips in range(1, rank+1):
        for adjacency in _candidates(rank, tips):
            distinct.setdefault(canonical(0, dict(enumerate(adjacency))), adjacency)
    return tuple(distinct.values())


def split(labels):
    x, y = labels
    return 0, {0: {("leaf", x), ("leaf", y)}, ("leaf", x): set(), ("leaf", y): set()}


def sides(generator):
    """Arc occurrences in a fixed order."""
    return tuple((u, v) for u, children in enumerate(generator) for v in children)


def expand(generator, tip_labels, words):
    """Subdivide generator arcs in order and install their labelled leaves."""
    arcs = sides(generator)
    tips = [v for v, ch in enumerate(generator) if not ch]
    graph = {i: set() for i in range(len(generator))}

    def add_leaf(u, x):
        leaf = ("leaf", x)
        if leaf in graph:
            raise ValueError("duplicate label")
        graph[leaf] = set()
        graph[u].add(leaf)

    for v, x in zip(tips, tip_labels, strict=True):
        add_leaf(v, x)
    index = len(generator)
    for (u, v), word in zip(arcs, words, strict=True):
        for x in word:
            graph[u].add(index)
            graph[index] = set()
            add_leaf(index, x)
            u = index
            index += 1
        if v in graph[u]:
            raise ValueError("unprotected parallel arc")
        graph[u].add(v)
    return 0, graph


def placements(generator, labels):
    """Enumerate all legal attachment words, allowing isomorphic repetitions."""
    n = len(labels)
    arcs = sides(generator)
    tips = sum(not children for children in generator)
    pairs = [i for i in range(len(arcs)-1) if arcs[i] == arcs[i+1]]
    if n < tips + len(pairs):
        return
    for cuts in combinations_with_replacement(range(tips, n+1), len(arcs)-1):
        boundaries = (tips,) + cuts + (n,)
        if any(boundaries[i] == boundaries[i+2] for i in pairs):
            continue
        for line in permutations(labels):
            yield line[:tips], tuple(line[u:v] for u, v in zip(boundaries, boundaries[1:]))


def simple_networks(labels, k):
    """Enumerate nonisomorphic simple components with at most k reticulations."""
    if len(labels) < 2 or len(set(labels)) != len(labels) or k < 0:
        raise ValueError("distinct ports and a nonnegative level are required")
    if len(labels) == 2:
        yield split(labels)
    for rank in range(1, k+1):
        for generator in generators(rank):
            seen = set()
            for tips, words in placements(generator, labels):
                graph = expand(generator, tips, words)
                key = canonical(*graph)
                if key not in seen:
                    seen.add(key)
                    yield graph


def mask_key(network, masks):
    """Ordinary record vector of a labelled network for the given masks."""
    return tuple(canonical(*induced(*network, mask)) for mask in masks if len(mask) >= 2)


def witness(labels, k, masks):
    """An indistinguishable local pair, or None if the local map is injective."""
    labels = tuple(labels)
    universe = frozenset(labels)
    if len(labels) < 2 or len(universe) != len(labels) or k < 0:
        raise ValueError("invalid ports or level")
    masks = frozenset(frozenset(mask) for mask in masks)
    if any(not mask <= universe for mask in masks):
        raise ValueError("unknown port")
    if k == 0 or universe in masks:
        return None
    if len(labels) == 2:
        return split(labels), gall(labels[0], (labels[1],), ())
    for h, x, y in combinations(labels, 3):
        if not any({h, x, y} <= mask for mask in masks):
            other = tuple(v for v in labels if v not in (h, x, y))
            return gall(h, (x, y), other), gall(h, (y, x), other)
    if len(labels) == 4 and k >= 3:
        return level_three_pair(labels)
    width = min(len(labels), min(k+1, max(4, k)))
    if all(any(set(A) <= mask for mask in masks) for A in combinations(labels, width)):
        return None
    seen = {}
    for network in simple_networks(labels, k):
        key = mask_key(network, masks)
        if key in seen:
            return seen[key], network
        seen[key] = network
    return None


def uniform_order(n, k):
    """Compute the uniform threshold by the finite deletion tests."""
    if n < 3 or k < 1:
        raise ValueError("the all-guide test takes n >= 3, k >= 1")
    lower = min(n, 3 + k//3)
    for m in range(min(k+1, n, max(4, k)), lower, -1):
        labels = tuple(range(m))
        if witness(labels, k, combinations(labels, m-1)) is not None:
            return m
    return lower


def guide_witness(guide, k, family):
    """Test a fixed rooted guide represented by tuples of children.

    Each leaf is a distinct non-tuple taxon. Return None if the test
    succeeds or (vertex path, colliding pair on child indices) otherwise.
    """
    sites = {}
    leaves = set()

    def clades(v, path):
        if not isinstance(v, tuple):
            if v in leaves:
                raise ValueError("duplicate taxon")
            leaves.add(v)
            return {v}
        if len(v) < 2 or (k == 0 and len(v) != 2):
            raise ValueError("the guide is not realizable at this level")
        sites[path] = [clades(child, path+(i,)) for i, child in enumerate(v)]
        return set().union(*sites[path])

    clades(guide, ())
    sets = [frozenset(Y) for Y in family]
    if any(not Y <= leaves for Y in sets) or k < 0:
        raise ValueError("family or level is invalid")
    for path, children in sites.items():
        masks = [{i for i, c in enumerate(children) if c & Y} for Y in sets]
        pair = witness(range(len(children)), k, masks)
        if pair is not None:
            return path, pair
    return None


def level_three_pair(labels):
    """The common-star ambiguity in van Iersel et al., Figure 1 (2022)."""
    a, b, c, d = labels
    g = ((1, 2), (3, 5), (4, 6), (6, 7), (5, 7), (), (), ())
    first = [(a,)] + [() for _ in sides(g)[1:]]
    second = [(), (a,)] + [() for _ in sides(g)[2:]]
    return expand(g, (b, d, c), first), expand(g, (b, d, c), second)


def action(generator):
    """All vertex automorphisms fixing tips and both occurrences of parallel pairs."""
    parents = [[] for _ in generator]
    fixed = {0}
    for u, children in enumerate(generator):
        if not children:
            fixed.add(u)
        for v in children:
            parents[v].append(u)
        if len(children) == 2 and children[0] == children[1]:
            fixed.update((u, children[0]))
    images = []
    taken = set()

    def search():
        v = len(images)
        if v == len(generator):
            yield tuple(images)
            return
        inputs = sorted(images[p] for p in parents[v])
        for u in ([v] if v in fixed else range(len(generator))):
            if u in taken or (u != v and u in fixed):
                continue
            if len(generator[u]) != len(generator[v]) or inputs != parents[u]:
                continue
            taken.add(u)
            images.append(u)
            yield from search()
            images.pop()
            taken.remove(u)

    return tuple(search())


def arc_action(generator):
    """Convert the vertex action to arc occurrence permutations."""
    arcs = sides(generator)
    for images in action(generator):
        yield tuple(i if (images[u], images[v]) == (u, v)
                    else arcs.index((images[u], images[v])) for i, (u, v) in enumerate(arcs))
