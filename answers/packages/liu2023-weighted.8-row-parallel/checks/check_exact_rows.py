"""Replay weighted sharding against a direct rational path oracle."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from random import Random


def make_locus(labels, generator):
    """Place labels on pendant vertices of a random tree."""
    size = len(labels)
    edges = [
        (size + vertex, size + generator.randrange(vertex), generator.randrange(5))
        for vertex in range(1, size)
    ]
    edges.extend((leaf, size + leaf, generator.randrange(5)) for leaf in range(size))
    return labels, edges, 2 * size


def locus_distances(locus):
    """Sum edge cuts separating each pair of labels."""
    labels, edges, _ = locus
    distance = {pair: 0 for pair in combinations(labels, 2)}
    for cut_u, cut_v, weight in edges:
        remaining = [edge for edge in edges if edge[:2] != (cut_u, cut_v)]
        component = {cut_u}
        while True:
            extended = component | {
                v if u in component else u
                for u, v, _ in remaining
                if u in component or v in component
            }
            if extended == component:
                break
            component = extended
        for pair in distance:
            x, y = map(labels.index, pair)
            if (x in component) != (y in component):
                distance[pair] += weight
    return distance


def tree_walk(locus, start):
    labels, edges, vertices = locus
    adjacency = [[] for _ in range(vertices)]
    for u, v, weight in edges:
        adjacency[u].append((v, weight))
        adjacency[v].append((u, weight))
    visited = {}
    stack = [(labels.index(start), -1, 0)]
    while stack:
        u, parent, distance = stack.pop()
        if u < len(labels):
            visited[labels[u]] = distance
        stack.extend((v, u, distance + weight) for v, weight in adjacency[u] if v != parent)
    return visited


def finish(statistic):
    total, count = statistic
    return total / count if count else None


def verify(taxa, loci, normalize):
    pairs = list(combinations(range(taxa), 2))
    distances = [locus_distances(locus) for locus in loci]
    divisors = [
        max(1, max(dist.values(), default=0)) if normalize else 1
        for dist in distances
    ]
    expected = {}
    for pair in pairs:
        terms = [
            Fraction(dist[pair], divisor)
            for dist, divisor in zip(distances, divisors)
            if pair in dist
        ]
        expected[pair] = finish((sum(terms), len(terms)))
    for locus, dist in zip(loci, distances):
        labels = locus[0]
        diameter = max(dist.values(), default=0)
        for x in labels:
            paths = tree_walk(locus, x)
            for y in labels:
                assert paths[y] == (0 if x == y else dist[tuple(sorted((x, y)))])
                if paths[y] == max(paths.values()):
                    assert max(tree_walk(locus, y).values()) == diameter
    costs = [vertices + 2 * len(edges) + 1 for _, edges, vertices in loci]
    work = taxa * taxa + sum(len(locus[0]) * cost for locus, cost in zip(loci, costs))
    for processors in range(1, taxa + 1):
        width = (work + processors - 1) // processors
        rows = {}
        for x, y in pairs:
            rows.setdefault(x, {})[y] = {}
        for x in range(taxa):
            offset = 0
            for locus, cost in zip(loci, costs):
                if x not in locus[0]:
                    continue
                paths = tree_walk(locus, x)
                endpoint = max(paths, key=paths.get)
                diameter = max(tree_walk(locus, endpoint).values())
                divisor = max(1, diameter) if normalize else 1
                for y in locus[0]:
                    if x < y:
                        partial = rows[x][y]
                        total, count = partial.get(offset // width, (Fraction(0), 0))
                        partial[offset // width] = total + Fraction(paths[y], divisor), count + 1
                offset += cost
        actual = {
            (x, y): finish((sum(total for total, _ in rows[x][y].values()),
                            sum(count for _, count in rows[x][y].values())))
            for x, y in pairs
        }
        assert actual == expected


if __name__ == "__main__":
    generator = Random(20261206)
    for weights in combinations_with_replacement(range(3), 3):
        stars = [((0, 1, 2), [(0, 3, a), (1, 3, b), (2, 3, c)], 4)
                 for a, b, c in (weights, weights[::-1])]
        verify(4, stars, True)
        verify(4, stars, False)
    for _ in range(160):
        taxa = generator.randrange(1, 9)
        loci = [
            make_locus(tuple(sorted(generator.sample(range(taxa), generator.randrange(1, taxa + 1)))),
                       generator)
            for _ in range(generator.randrange(11))
        ]
        verify(taxa, loci, True)
        verify(taxa, loci, False)
    assert finish((Fraction(1 + 9), 4)) == Fraction(5, 2)
    assert finish((Fraction(1 + 9), 4)) != (Fraction(1, 1) + Fraction(9, 3)) / 2
    print("Exact weighted row, shard and diameter checks passed")
