#!/usr/bin/env python3
"""Finite split-index, neighbor-joining, and quartet-history checks."""

from fractions import Fraction
from itertools import combinations, product
from random import Random


def connect(graph, a, b, value):
    graph.setdefault(a, {})[b] = value
    graph.setdefault(b, {})[a] = value


def path_distances(graph, start, avoid=None):
    result = {start: 0}
    queue = [(start, avoid)]
    for curr, parent in queue:
        for nxt, weight in graph[curr].items():
            if nxt != parent:
                result[nxt] = result[curr] + weight
                queue.append((nxt, curr))
    return result


def tree_splits(graph, n):
    taxa = frozenset(range(n))
    result = {}
    for a, neighbors in graph.items():
        for b, weight in neighbors.items():
            if a >= b:
                continue
            side = frozenset(path_distances(graph, a, b)) & taxa
            if 0 not in side:
                side = taxa - side
            if 2 <= len(side) <= n - 2:
                result[side] = weight
    return result


def index(distance, left, taxa):
    return min(
        (max(distance[a, b] + distance[c, d], distance[a, d] + distance[c, b])
         - distance[a, c] - distance[b, d]) / 2
        for (a, c), (b, d) in product(combinations(left, 2), combinations(taxa - left, 2))
    )


def random_tree(n, rng):
    graph = {}
    for leaf in range(3):
        connect(graph, n, leaf, Fraction(1))
    for leaf in range(3, n):
        edges = [(a, b) for a, neighbors in graph.items() for b in neighbors if a < b]
        a, b = rng.choice(edges)
        graph[a].pop(b)
        graph[b].pop(a)
        v = n + leaf - 2
        for x in (a, b, leaf):
            connect(graph, x, v, Fraction(1))
    for a, neighbors in graph.items():
        for b in neighbors:
            if a < b:
                # Deliberately include true branches shorter than the error radius.
                length = rng.choice((Fraction(1, 5), Fraction(1, 2), Fraction(1), Fraction(4), Fraction(7)))
                connect(graph, a, b, length)
    return graph


def neighbor_joining(distance, n):
    active, graph = set(range(n)), {}
    distance = dict(distance)
    i = n
    while len(active) > 3:
        totals = {x: sum(distance[x, y] for y in active) for x in active}
        def criterion(ab):
            a, b = ab
            return ((len(active) - 2) * distance[a, b] - totals[a] - totals[b], a, b)
        a, b = min(combinations(sorted(active), 2), key=criterion)
        active -= {a, b}
        connect(graph, a, i, 1)
        connect(graph, b, i, 1)
        for x in active:
            distance[x, i] = distance[i, x] = (distance[x, a] + distance[x, b] - distance[a, b]) / 2
        distance[i, i] = Fraction(0)
        active.add(i)
        i += 1
    for x in active:
        connect(graph, x, i, 1)
    return graph


def check_splits():
    rng = Random(528)
    checks = rejected = 0
    xi = Fraction(1)
    for n in range(4, 9):
        taxa = frozenset(range(n))
        for _ in range(70):
            graph = random_tree(n, rng)
            truth = tree_splits(graph, n)
            metric = {(a, b): Fraction(d) for a in taxa
                      for b, d in path_distances(graph, a).items() if b in taxa}
            estimate = dict(metric)
            for a, b in combinations(taxa, 2):
                error = Fraction(rng.randrange(-9, 10), 10)
                estimate[a, b] = estimate[b, a] = max(0, metric[a, b] + error)
            candidates = tree_splits(neighbor_joining(estimate, n), n)
            retained = {side for side in candidates if index(estimate, side, taxa) > 2 * xi}
            assert retained <= set(truth)
            assert {s for s, w in truth.items() if w >= 4 * xi} <= retained
            rejected += len(set(candidates) - set(truth))
            for size in range(2, n - 1):
                for rest in combinations(range(1, n), size - 1):
                    side = frozenset((0, *rest))
                    actual = index(metric, side, taxa)
                    assert actual == truth.get(side, 0)
                    assert abs(index(estimate, side, taxa) - actual) < 2 * xi
                    checks += 1
    assert rejected > 0
    return checks, rejected


def join(a, b):
    if a is None:
        return b
    if b is None:
        return a
    return a, b


def clades(tree):
    if isinstance(tree, int):
        return [frozenset((tree,))]
    left, right = (clades(child) for child in tree)
    return [left[0] | right[0], *left, *right]


def split_of_pair(pair):
    pair = frozenset(pair)
    return min(tuple(sorted(pair)), tuple(sorted(frozenset(range(4)) - pair)))


def check_histories():
    ordered_pairs = [(a, b) for a in range(4) for b in range(4) if a != b]
    checks = 0
    for split in ((0, 1), (0, 2), (0, 3)):
        remainder = sorted(set(range(4)) - set(split))
        for length in range(5):
            for history in product(ordered_pairs, repeat=length):
                slots = list(range(4))
                for donor, recipient in history:  # Most recent event first.
                    slots[donor] = join(slots[donor], slots[recipient])
                    slots[recipient] = None
                gene = join(join(*(slots[x] for x in split)), join(*(slots[x] for x in remainder)))
                displayed = {split_of_pair(c) for c in clades(gene) if len(c) == 2}
                assert displayed == {split_of_pair(history[0]) if history else split}
                checks += 1
    return checks


def check_probability_regions():
    checks = 0
    denominator = 24
    for mass in (Fraction(3, 4), Fraction(1, 2), Fraction(5, 12), Fraction(1, 3), Fraction(1, 6)):
        max_overlap = 0
        for a in range(denominator + 1):
            for b in range(denominator + 1 - a):
                p = tuple(Fraction(x, denominator) for x in (a, b, denominator - a - b))
                compatible = [i for i, value in enumerate(p) if value >= mass]
                max_overlap = max(max_overlap, len(compatible))
                for i in compatible:
                    gamma = tuple((pj - mass * (j == i)) / (1 - mass) for j, pj in enumerate(p))
                    assert all(weight >= 0 for weight in gamma)
                    assert sum(gamma) == 1
                    assert tuple(mass * (j == i) + (1 - mass) * g for j, g in enumerate(gamma)) == p
                checks += 1
        assert max_overlap == min(3, 1 // mass)
    return checks


if __name__ == "__main__":
    indices, removed = check_splits()
    histories = check_histories()
    probability_regions = check_probability_regions()
    print(f"Verified {indices:,} split indices, removed {removed:,} false NJ splits, "
          f"checked {histories:,} transfer histories and {probability_regions:,} probability vectors.")
