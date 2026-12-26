"""Independent tree enumeration and graph-coloring checks."""

from functools import lru_cache
from itertools import combinations, product
from random import Random

from solve import (chromatic, combine, complete, graph, optimal_coloring, pair_requirements,
                   root_graphs, solve, tree_from_clusters)


def partitions(items):
    if not items:
        yield ()
        return
    x, *tail = items
    for part in partitions(tail):
        yield ((x,), *part)
        for i, block in enumerate(part):
            yield (*part[:i], (x, *block), *part[i + 1:])


@lru_cache(None)
def all_trees(leaves):
    if len(leaves) == 1:
        return (leaves[0],)
    return tuple(children for partition in partitions(leaves) if len(partition) > 1
                 for children in product(*(all_trees(tuple(block)) for block in partition)))


def clusters(tree):
    if isinstance(tree, int):
        return {frozenset([tree])}
    below = [clusters(child) for child in tree]
    found = set().union(*below)
    return found | {frozenset().union(*found)}


def count_nodes(tree):
    return 0 if isinstance(tree, int) else 1 + sum(map(count_nodes, tree))


def pair_lca(tree, p):
    choices = [C for C in clusters(tree) if set(p) <= C]
    return min(choices, key=len)


def displays(tree, required):
    data = clusters(tree)
    return all(any(x in C and y in C and z not in C for C in data) for x, y, z in required)


def brute_graph(G):
    order = list(G)
    for k in range(len(order) + 1):
        for assignment in product(range(k), repeat=len(order)):
            if all(assignment[i] != assignment[j] for i, x in enumerate(order)
                   for j, y in enumerate(order) if y in G[x]):
                return k
    raise AssertionError("graph could not be colored")


def check_coloring():
    for n in range(6):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            G = graph(range(n), (e for i, e in enumerate(edges) if mask >> i & 1))
            expected = brute_graph(G)
            assert chromatic(G) == expected
            cell = optimal_coloring(G)
            assert len(cell) == expected
            assert sum(map(len, cell)) == n
            assert set().union(*cell) == set(G)
            assert all(not G[v] & group for group in cell for v in group)


def all_triplets(n):
    return [(x, y, z) for x, y in combinations(range(n), 2) for z in range(n) if z not in (x, y)]


def check_exhaustive_tree_oracle():
    checked = 0
    for n in range(1, 7):
        possible = all_triplets(n)
        masks = [(frozenset(t for t in possible if displays(tree, [t])), count_nodes(tree))
                 for tree in all_trees(tuple(range(n)))]
        if n <= 4:
            instances = (frozenset(t for i, t in enumerate(possible) if mask >> i & 1)
                         for mask in range(1 << len(possible)))
        else:
            rng = Random(210 + n)
            cases = []
            for _ in range(90):
                universe = rng.choice(masks)[0] if rng.randrange(2) else possible
                universe = tuple(sorted(universe))
                cases.append(frozenset(rng.sample(universe, rng.randrange(len(universe) + 1))))
            instances = iter(cases)
        for required in instances:
            expected = min((k for shown, k in masks if required <= shown), default=None)
            result = solve(n, sorted(required))
            assert result["optimum"] == expected
            if expected is not None:
                assert count_nodes(result["tree"]) == expected
                assert displays(result["tree"], required)
            checked += 1
    return checked


def three_leaf_blocks(k, strong, weak=()):
    z = 3 * k
    result = [(3 * i, 3 * i + 1, z) for i in range(k)]
    result.extend((3 * i + 1, 3 * i + 2, z) for i in range(k))
    for i, j in strong:
        result.append((3 * i, 3 * i + 1, 3 * j))
        result.append((3 * i + 1, 3 * i + 2, 3 * j + 1))
    for i, j in weak:
        result.append((3 * i, 3 * i + 1, 3 * j))
    return z + 1, sorted(result)


def check_reduction():
    instances = [
        three_leaf_blocks(4, [(0, 1), (1, 2), (2, 3)], [(0, 3)]),
        three_leaf_blocks(5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]),
    ]
    for (n, R), expected in zip(instances, (3, 4), strict=True):
        blocks, H, K, flat = root_graphs(frozenset(range(n)), R)
        assert flat and sum(len(C) == 3 for C in blocks) == (n - 1) // 3
        assert chromatic(H) == chromatic(K) == expected - 1
        assert displays(solve(n, R)["tree"], R)
        assert solve(n, R)["method"] == "root_chromatic_certificate"
        assert solve(n, R)["optimum"] == expected
    for k in range(2, 7):
        z = 3 * k
        R = [(3 * i, 3 * i + 2, z) for i in range(k)]
        R.extend((3 * i, 3 * i + 1, 3 * j + 2) for i in range(k) for j in range(k) if i != j)
        _, H, K, flat = root_graphs(frozenset(range(z + 1)), R)
        assert flat and chromatic(H) == k and chromatic(K) == 1
        solution = solve(z + 1, sorted(R))
        assert solution["optimum"] == 3 and displays(solution["tree"], R)


def check_pairwise_gap():
    n = 7
    taxa = frozenset(range(n))
    R = [(0, 3, 5), (0, 4, 2), (2, 3, 1), (5, 6, 2)]
    reqs, G = pair_requirements(R)
    assert chromatic(G) == 2
    color = optimal_coloring(G)
    assert complete(taxa, combine(reqs, color)) is None
    witnesses = [
        (((0, 4), 2, 3), 1, (5, 6)),
        ((((0, 3), 4, 5, 6), 2), 1),
        (((0, 3, 4), 2), 1, (5, 6)),
    ]
    pairs = [tuple(sorted(p)) for p, _ in reqs]
    for tree, (i, j) in zip(witnesses, [(0, 2), (1, 3), (0, 1)], strict=True):
        assert displays(tree, R)
        assert pair_lca(tree, pairs[i]) == pair_lca(tree, pairs[j])
    result = solve(n, R)
    assert result["optimum"] == 4 and count_nodes(result["tree"]) == 4
    assert displays(result["tree"], R)
    feasible = [tree for tree in all_trees(tuple(sorted(taxa))) if displays(tree, R)]
    assert min(map(count_nodes, feasible)) == 4
    closure = [triplet for triplet in all_triplets(n)
               if all(displays(tree, [triplet]) for tree in feasible)]
    assert closure == R
    assert displays(tree_from_clusters(taxa, complete(taxa, reqs)), R)


if __name__ == "__main__":
    check_coloring()
    tested = check_exhaustive_tree_oracle()
    check_reduction()
    check_pairwise_gap()
    print(f"All graphs on at most five vertices and {tested:,} rooted-triplet inputs matched independent oracles.")
    print("Flat-block chromatic shortcuts, unbounded root-color gap family, and seven-leaf pairwise gap passed.")
