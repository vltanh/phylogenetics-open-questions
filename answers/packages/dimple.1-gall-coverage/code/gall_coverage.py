"""Exact rooted gall restrictions and raw first-fit schedules."""

from fractions import Fraction
from itertools import combinations, islice
from math import comb, isqrt


def gall(hybrid, first, second):
    """Return the adjacency of a rooted simple gall with two ordered arms."""
    root = ("root",)
    reticulation = ("reticulation",)
    graph = {root: set(), reticulation: {("leaf", hybrid)}, ("leaf", hybrid): set()}
    for arm in (first, second):
        previous = root
        for port in arm:
            ordinary = ("attachment", port)
            leaf = ("leaf", port)
            graph[previous].add(ordinary)
            graph[ordinary] = {leaf}
            graph[leaf] = set()
            previous = ordinary
        graph[previous].add(reticulation)
    return root, graph


def predecessors(graph):
    result = {v: set() for v in graph}
    for v, neighbors in graph.items():
        for u in neighbors:
            result[u].add(v)
    return result


def induced(root, graph, ports):
    """Restrict a rooted DAG to selected leaves using standard LSA reduction."""
    incoming = predecessors(graph)
    dominators = {root: {root}}
    left = {u: len(ps) for u, ps in incoming.items()}
    order = [root]
    for v in order:
        for u in graph[v]:
            left[u] -= 1
            if left[u] == 0:
                dominators[u] = set.intersection(*(dominators[p] for p in incoming[u])) | {u}
                order.append(u)
    if len(order) != len(graph):
        raise ValueError("a single-root DAG is required")
    leaves = [("leaf", port) for port in ports]
    if not leaves:
        raise ValueError("empty restrictions are undefined")
    stable = set.intersection(*(dominators[leaf] for leaf in leaves))
    local_root = next(v for v in reversed(order) if v in stable)
    keep = set(leaves)
    queue = list(leaves)
    for v in queue:
        if v == local_root:
            continue
        for u in incoming[v] - keep:
            keep.add(u)
            queue.append(u)
    local = {v: graph[v] & keep for v in keep}
    while True:
        incoming = predecessors(local)
        suppress = next((v for v in local if len(incoming[v]) == 1 and len(local[v]) == 1), None)
        if suppress is None:
            break
        before = next(iter(incoming[suppress]))
        after = next(iter(local[suppress]))
        local[before].remove(suppress)
        local[before].add(after)
        del local[suppress]
    return local_root, local


def signature(root, graph):
    """Read a normalized gall or tree with labels from its graph topology."""
    incoming = predecessors(graph)
    hybrids = [u for u, parents in incoming.items() if len(parents) == 2]
    if not hybrids:
        def tree(v):
            if not graph[v]:
                return ("leaf", v[1])
            return ("tree", frozenset(tree(u) for u in graph[v]))
        return tree(root)
    if len(hybrids) != 1:
        raise ValueError("the signature expects at most one reticulation")
    (h,) = hybrids
    (leaf,) = graph[h]
    assert not graph[leaf]
    arms = []
    for u in graph[root]:
        arm = []
        while u != h:
            (tip,) = (v for v in graph[u] if not graph[v])
            arm.append(tip[1])
            (u,) = (v for v in graph[u] if graph[v])
        arms.append(tuple(arm))
    return "gall", leaf[1], frozenset(arms)


def first_fit(items, capacity):
    """Return groups from a sequence of (item label, positive size) pairs."""
    packs = []
    free = []
    for item, size in items:
        if not 1 <= size <= capacity:
            raise ValueError("items must already fit within a group")
        index = next((i for i, left in enumerate(free) if left >= size), len(packs))
        if index == len(packs):
            packs.append([])
            free.append(capacity)
        packs[index].append(item)
        free[index] -= size
    return tuple(tuple(group) for group in packs)


def block_colors(m):
    """Color triples of block IDs so each color comprises disjoint triples."""
    modulus = max(2, m)
    while any(modulus % i == 0 for i in range(2, isqrt(modulus) + 1)):
        modulus += 1
    colors = {}
    for i, j, k in combinations(range(m), 3):
        key = ((i + j + k) % modulus, (i*j + i*k + j*k) % modulus)
        colors.setdefault(key, []).append((i, j, k))
    return colors


def matchings(m, d, q):
    """Greedily color d-sets with a limit q on the size of each matching."""
    if not 1 <= d <= m or q < 1:
        raise ValueError("invalid matching size or capacity")
    incident = [set() for _ in range(m)]
    colors, full = [], set()
    for edge in combinations(range(m), d):
        forbidden = full.union(*(incident[i] for i in edge))
        color = 0
        while color in forbidden:
            color += 1
        if color == len(colors):
            colors.append([])
        colors[color].append(edge)
        for i in edge:
            incident[i].add(color)
        if len(colors[color]) == q:
            full.add(color)
    return colors


def schedule(labels, capacity, d=3):
    """Yield permutations whose first-fit bins cover every d-set."""
    labels = tuple(labels)
    n = len(labels)
    if not 1 <= d <= min(n, capacity) or len(set(labels)) != n:
        raise ValueError("distinct labels and a feasible positive order are required")
    if n <= capacity:
        yield labels
        return
    size = capacity // d
    blocks = [labels[i:i+size] for i in range(0, n, size)]
    for matching in matchings(len(blocks), d, n // capacity):
        groups = [tuple(x for i in edge for x in blocks[i]) for edge in matching]
        used = {x for group in groups for x in group}
        padding = (x for x in labels if x not in used)
        sequence = []
        for group in groups:
            sequence.extend(group)
            sequence.extend(islice(padding, capacity - len(group)))
        sequence.extend(padding)
        yield tuple(sequence)


def coverage_probability(n, capacity, d):
    """Probability of covering a specified d-set in one uniform raw run."""
    if not 1 <= d <= n or capacity < 1:
        raise ValueError("invalid population size, order or capacity")
    full, remainder = divmod(n, capacity)
    return Fraction(full * comb(capacity, d) + comb(remainder, d), comb(n, d))


def triple_probability(n, capacity):
    return coverage_probability(n, capacity, 3)
