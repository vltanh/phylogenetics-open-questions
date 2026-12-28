"""Exact reconstruction of positive weighted binary cacti with at least four ports per cycle."""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations

from reconstruct import Graph, pair_key, read_pairs, reconstruct_circle, reconstruct_metric_tree


@dataclass(frozen=True)
class WeightedCactus:
    taxa: tuple
    cycles: tuple
    edges: tuple


def subtract_counts(whole, part):
    if not part <= whole:
        raise ValueError("path profiles disagree on a shared branch")
    return whole - part


def factor_lengths(values):
    """Invert a multiset of nonnegative subset sums after removing its minimum."""
    zero = values[0]
    remaining = Counter(v - zero for v in values)
    support = sorted(remaining)
    known = Counter({0: 1})
    remaining = subtract_counts(remaining, known)
    factors = Counter()
    cursor = 0
    while remaining:
        while support[cursor] not in remaining:
            cursor += 1
        gap = support[cursor]
        shifted = Counter({value + gap: count for value, count in known.items()})
        remaining = subtract_counts(remaining, shifted)
        known.update(shifted)
        factors[gap] += 1
    return factors


def quotient(cycle_counts):
    """Rooted positive tree obtained after contracting all zero count-metric edges.

    Twice the number of cycles visited is a tree distance with edge weights
    equal to the sum of the endpoint ranks (zero or one). Root-tip meeting
    depths identify the vertices and orient each edge; a rank must agree on
    every root-to-leaf path in which it occurs.
    """
    n = len(cycle_counts)
    root = frozenset(range(n))
    rank = {root: 0}
    for x in range(n):
        depth = 2 * cycle_counts[0][x]
        meets = [cycle_counts[0][x] + cycle_counts[0][y] - cycle_counts[x][y]
                 for y in range(n)]
        if min(meets) < 0 or max(meets) != depth:
            raise ValueError("inconsistent count-tree meeting depths")
        previous = old_rank = 0
        for h in sorted(set(meets) - {0}):
            child_rank = h - previous - old_rank
            node = frozenset(i for i, meet in enumerate(meets) if meet >= h)
            if child_rank not in (0, 1) or rank.setdefault(node, child_rank) != child_rank:
                raise ValueError("inconsistent cactus rank in the count tree")
            previous, old_rank = h, child_rank
        if old_rank != 0:
            raise ValueError("a leaf is incident to an unaccounted cycle")
    children = {node: [] for node in rank}
    for node in rank.keys() - {root}:
        parent = min((other for other in rank if node < other), key=len)
        children[parent].append(node)
    return rank, children


def one_gap(profile):
    if profile.total() != 1:
        raise ValueError("expected exactly one arc contrast at the current cycle")
    return next(iter(profile))


def read_circles(factors, cycle_counts):
    rank, children = quotient(cycle_counts)
    taxa = frozenset(range(len(cycle_counts)))
    summary = {}
    circles = {}
    for node in sorted(rank, key=len):
        branches = children[node]
        residents = node.difference(*branches)
        if rank[node] == 0:
            summary[node] = (min(residents), Counter()) if residents else summary[branches[0]]
            continue
        if residents or len(branches) < 3:
            raise ValueError("each cycle requires at least four incident branches")
        up = taxa - node
        contrasts = {}
        root_rows = {}
        for branch in branches:
            x, known = summary[branch]
            root_rows[branch] = subtract_counts(factors[0, x], known)
        outside = root_rows[branches[0]].copy()
        for row in root_rows.values():
            outside &= row
        for branch, row in root_rows.items():
            contrasts[up, branch] = one_gap(subtract_counts(row, outside))
        for b, c in combinations(branches, 2):
            x, xknown = summary[b]
            y, yknown = summary[c]
            residual = subtract_counts(factors[pair_key(x, y)], xknown + yknown)
            contrasts[b, c] = one_gap(residual)
        circle = reconstruct_circle([up, *branches], contrasts)
        circles[frozenset(circle.order)] = circle
        b = branches[0]
        x, known = summary[b]
        summary[node] = x, known + Counter({contrasts[up, b]: 1})
    return circles


def expand_tree(n, tree, circles):
    """Match each recovered cycle to the tree vertex with its labelled branches."""
    adj = {}
    for u, v, _ in tree:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    order = [0]
    parent = {0: None}
    for u in order:
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
    taxa = frozenset(range(n))
    below = {}
    for u in reversed(order):
        desc = {u} if u < n else set()
        for v in adj[u]:
            if v != parent[u]:
                desc.update(below[v])
        below[u] = frozenset(desc)

    graph = Graph(n)
    socket = {}
    cycles = []
    matched = set()
    for u in order:
        blocks = {v: taxa - below[u] if v == parent[u] else below[v] for v in adj[u]}
        star = frozenset(blocks.values())
        if star in circles:
            circle = circles[star]
            ports = {b: graph.fresh() for b in circle.order}
            cycle = tuple(ports[b] for b in circle.order)
            for i, length in enumerate(circle.gaps):
                graph.connect(cycle[i], cycle[(i + 1) % len(cycle)], length)
            cycles.append(cycle)
            matched.add(star)
            for v, b in blocks.items():
                socket[u, v] = ports[b]
        else:
            if len(adj[u]) != (1 if u < n else 3):
                raise ValueError("unmatched branching vertex in the contracted tree")
            vertex = u if u < n else graph.fresh()
            for v in adj[u]:
                socket[u, v] = vertex
    if matched != circles.keys():
        raise ValueError("the metric tree does not contain every required cycle")
    for u, v, w in tree:
        graph.connect(socket[u, v], socket[v, u], w)
    return graph, tuple(cycles)


def reconstruct_cactus(labels, pairs):
    """Return an exact weighted cactus from full path-length multisets, retaining ties.

    Labels can be any distinct hashable objects. Supply an iterable of positive
    rationals per unordered pair. The class includes trees and permits
    arbitrary positive rational weights and repeated lengths.
    """
    labels = tuple(labels)
    if len(labels) == 2:
        single = {p: tuple(ds) for p, ds in pairs.items()}
        if any(len(ds) != 1 for ds in single.values()):
            raise ValueError("the two-taxon cactus must be a single edge")
        tree = reconstruct_metric_tree(labels, {p: ds[0] for p, ds in single.items()})
        return WeightedCactus(labels, (), tree)
    labels, data = read_pairs(labels, pairs, None)
    n = len(labels)
    counts = [[0] * n for _ in labels]
    factors = {}
    for (x, y), values in data.items():
        size = len(values)
        if size & (size - 1):
            raise ValueError("a cactus path multiplicity must be a power of two")
        counts[x][y] = counts[y][x] = size.bit_length() - 1
        factors[x, y] = factor_lengths(values)
    circles = read_circles(factors, counts)
    bridges = {p: values[0] for p, values in data.items()}
    for circle in circles.values():
        for pair, arc in circle.distances().items():
            a, b = pair
            for x in a:
                for y in b:
                    bridges[pair_key(x, y)] -= arc
    tree = reconstruct_metric_tree(range(n), bridges)
    graph, cycles = expand_tree(n, tree, circles)
    if graph.all_paths(n) != data:
        raise ValueError("reconstructed graph disagrees with the original observations")
    edges = tuple((u, v, w) for u, row in enumerate(graph.adj) for v, w in row.items() if u < v)
    return WeightedCactus(labels, cycles, edges)
