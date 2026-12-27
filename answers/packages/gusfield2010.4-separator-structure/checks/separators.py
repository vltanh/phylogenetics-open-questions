"""Candidate enumeration from a chordal supergraph's subtree model."""

from itertools import combinations, product


def subsets(items):
    items = tuple(items)
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def edge_set(hulls):
    return {frozenset((a, b)) for a, b in combinations(range(len(hulls)), 2)
            if hulls[a] & hulls[b]}


def graph_neighbors(n, edges):
    neighbors = [set() for _ in range(n)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    return neighbors


def components(neighbors, removed):
    unseen = set(range(len(neighbors))) - removed
    while unseen:
        root = unseen.pop()
        reached = {root}
        stack = [root]
        while stack:
            vertex = stack.pop()
            new = neighbors[vertex] & unseen
            reached.update(new)
            unseen.difference_update(new)
            stack.extend(new)
        yield reached


def minimal(neighbors, candidate):
    full = 0
    for component in components(neighbors, candidate):
        boundary = set().union(*(neighbors[v] for v in component)) - component
        if boundary == candidate:
            full += 1
            if full == 2:
                return True
    return False


def bridge_bags(tree_edges, hulls):
    return [frozenset(i for i, hull in enumerate(hulls) if u in hull and v in hull)
            for u, v in tree_edges]


def bounds(tree_edges, hulls, edges):
    fill = edge_set(hulls) - edges
    touched = set().union(*fill)
    bags = bridge_bags(tree_edges, hulls)
    bad_bags = sum(any(edge <= bag for edge in fill) for bag in bags)
    x, f = len(touched), len(fill)
    overlap = min(4**x, 2**x * (2**f - 1))
    return len(bags) * 2**x + overlap, bad_bags * 2**x + overlap, overlap


def overlap_candidates(hulls, fill, touched, use_fill_sets):
    overlaps = {edge: set.intersection(*(set(hulls[v]) for v in edge)) for edge in fill}
    clean = set(range(len(hulls))) - touched
    if use_fill_sets:
        for chosen in subsets(fill):
            if not chosen:
                continue
            region = set().union(*(overlaps[edge] for edge in chosen))
            outside = {i for i in clean if hulls[i] & region}
            for inside in subsets(touched):
                yield frozenset(outside.union(inside))
    else:
        vertices = tuple(touched)
        for labels in product(range(4), repeat=len(vertices)):
            groups = [set() for _ in range(4)]
            for vertex, label in zip(vertices, labels):
                groups[label].add(vertex)
            left, right, inside, _ = groups
            region = set().union(*(overlap for pair, overlap in overlaps.items()
                                   if pair & left and pair & right))
            if region:
                yield frozenset(inside.union(i for i in clean if hulls[i] & region))


def candidate_separators(tree_edges, hulls, edges, use_fill_sets=None):
    fill = edge_set(hulls) - edges
    touched = set().union(*fill)
    if use_fill_sets is None:
        use_fill_sets = 2**len(touched) * (2**len(fill) - 1) <= 4**len(touched)
    for bag in bridge_bags(tree_edges, hulls):
        for inside in subsets(bag & touched):
            yield frozenset((bag - touched).union(inside))
    yield from overlap_candidates(hulls, fill, touched, use_fill_sets)


def separators(tree_edges, hulls, edges, use_fill_sets=None):
    neighbors = graph_neighbors(len(hulls), edges)
    candidates = set(candidate_separators(tree_edges, hulls, edges, use_fill_sets))
    return {candidate for candidate in candidates if minimal(neighbors, candidate)}
