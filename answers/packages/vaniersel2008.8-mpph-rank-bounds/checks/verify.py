"""Independent finite checks of ranks, bounds, sharp witnesses and reductions."""

from itertools import combinations, combinations_with_replacement, product
from random import Random

from approximation import (
    alternative_distance, approximate, certificate, endpoint_graph, phase_solution,
)


def genotype(a, b):
    return tuple(x if x == y else 2 for x, y in zip(a, b, strict=True))


def pair_options(row):
    free = [i for i, x in enumerate(row) if x == 2]
    for bits in product((0, 1), repeat=max(0, len(free) - 1)):
        a = list(row)
        for i, x in zip(free, (0,) + bits):
            a[i] = x
        yield tuple(a), tuple(1 - a[j] if x == 2 else x for j, x in enumerate(row))


def perfect(pairs):
    haplotypes = {h for endpoints in pairs for h in endpoints}
    if not haplotypes:
        return True
    width = len(next(iter(haplotypes)))
    return all(len({(h[j], h[k]) for h in haplotypes}) < 4
               for j, k in combinations(range(width), 2))


def connected_counts(pairs):
    adjacency = endpoint_graph(pairs)
    todo = set(adjacency)
    components = bipartite = 0
    while todo:
        start = todo.pop()
        color = {start: False}
        queue = [start]
        bip = True
        for vertex in queue:
            for neighbor in adjacency[vertex]:
                if neighbor not in color:
                    color[neighbor] = not color[vertex]
                    todo.remove(neighbor)
                    queue.append(neighbor)
                elif color[neighbor] == color[vertex]:
                    bip = False
        components += 1
        bipartite += bip
    return components, bipartite


def verify_matrix(rows):
    rows = list(dict.fromkeys(rows))
    best = None
    for pairs in product(*map(pair_options, rows)):
        if not perfect(pairs):
            continue
        cert = certificate(rows, pairs)
        size = cert["size"]
        components, bipartite = connected_counts(pairs)
        assert cert["rational_rank"] + bipartite == size
        assert cert["binary_rank"] + components == size
        adjacency = endpoint_graph(pairs)
        bridges = sum(a != b and alternative_distance(adjacency, a, b) is None for a, b in pairs)
        assert cert["coloops"] == bridges
        assert cert["lower_bound"] <= size <= cert["rank_upper_bound"]
        best = size if best is None else min(best, size)
    approximate_answer = approximate(rows)
    if best is None:
        assert approximate_answer is None, rows
        return
    assert approximate_answer["lower_bound"] <= best <= approximate_answer["size"]
    assert approximate_answer["size"] <= 2 * best
    if approximate_answer["coloops"] == 0:
        assert 3 * approximate_answer["size"] <= 4 * best
    pairs = phase_solution(rows)
    assert [genotype(a, b) for a, b in pairs] == rows and perfect(pairs)


def cycle_family(g, q):
    width = g * q
    bad_pairs = []
    good_pairs = []
    for group in range(q):
        haps = []
        start = group * g
        for vertex in range(g):
            hap = [0] * width
            hap[start] = int(vertex % 2 == 0)
            if vertex:
                hap[start + vertex] = 1
            haps.append(tuple(hap))
        flipped = [tuple(1 - x if j == start else x for j, x in enumerate(h)) for h in haps]
        bad_pairs.extend(zip(haps, haps[1:] + haps[:1]))
        good_pairs.extend(zip(flipped, flipped[1:] + flipped[:1]))
    rows = [genotype(a, b) for a, b in bad_pairs]
    assert len(set(rows)) == len(rows)
    assert [genotype(a, b) for a, b in good_pairs] == rows
    assert perfect(bad_pairs) and perfect(good_pairs)
    bad, good = certificate(rows, bad_pairs), certificate(rows, good_pairs)
    assert bad["girth"] == good["girth"] == g and bad["coloops"] == good["coloops"] == 0
    assert bad["size"] == bad["rank_upper_bound"] == g * q
    assert good["size"] == good["lower_bound"] == (g - 1) * q + 1


def cover_instance(vertices, edges):
    width = 2 * vertices + len(edges)

    def encoded(support, value):
        return tuple(value if j in support else 0 for j in range(width))

    rows = [encoded({i, vertices + i}, 1) for i in range(vertices)]
    rows += [encoded({u, v, 2 * vertices + i}, 2) for i, (u, v) in enumerate(edges)]
    return rows


def check_cover_reduction(vertices, edges):
    rows = cover_instance(vertices, edges)
    covers = [size for size in range(vertices + 1)
              for selected in combinations(range(vertices), size)
              if all(u in selected or v in selected for u, v in edges)]
    optimum = min(len(endpoint_graph(pairs)) for pairs in product(*map(pair_options, rows))
                  if perfect(pairs))
    assert optimum == vertices + len(edges) + min(covers)
    for pairs in product(*map(pair_options, rows)):
        if perfect(pairs):
            cover = set()
            for (a, b), marker in zip(pairs[vertices:], range(2 * vertices, len(rows[0]))):
                singleton = a if not a[marker] else b
                assert sum(singleton) == 1
                cover.add(singleton.index(1))
            assert all(u in cover or v in cover for u, v in edges)
            assert len(cover) <= len(endpoint_graph(pairs)) - vertices - len(edges)


def main():
    matrices = 0
    for width, nrows in ((2, 4), (3, 3)):
        for rows in combinations_with_replacement(product((0, 1, 2), repeat=width), nrows):
            verify_matrix(rows)
            matrices += 1
    random = Random(3824)
    for _ in range(500):
        verify_matrix([tuple(random.choices((0, 1, 2), k=4)) for _ in range(4)])
        matrices += 1
    for rows in ([], [()], [(2, 2, 2), (0, 0, 0), (0, 1, 1), (1, 0, 1)]):
        verify_matrix(rows)
    for g, q in product(range(4, 11, 2), (1, 2, 5)):
        cycle_family(g, q)
    edges = list(combinations(range(4), 2))
    for size in range(len(edges) + 1):
        for graph in combinations(edges, size):
            check_cover_reduction(4, graph)
    print(f"Verified {matrices} small matrices, 12 even-cycle witnesses, and all 64 graphs on four vertices.")


if __name__ == "__main__":
    main()
