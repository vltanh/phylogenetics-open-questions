#!/usr/bin/env python3
"""Independent exact oracles for the implementation and routing certificate."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import json
import random
from tree_swaps import Tree, CentroidCones, SwapScores


def distances(n, edges):
    # Deliberately independent Floyd-Warshall oracle for the small instances.
    d = [[None] * n for _ in range(n)]
    for v in range(n):
        d[v][v] = Q(0)
    for a, b, w in edges:
        d[a][b] = d[b][a] = Q(w)
    for c in range(n):
        for a in range(n):
            if d[a][c] is None:
                continue
            for b in range(n):
                if d[c][b] is not None:
                    value = d[a][c] + d[c][b]
                    if d[a][b] is None or value < d[a][b]:
                        d[a][b] = value
    return d


def prufer(n, word):
    degree = [1] * n
    for x in word:
        degree[x] += 1
    edges = []
    for x in word:
        leaf = next(v for v in range(n) if degree[v] == 1)
        edges.append((leaf, x, Q((leaf + 2 * x) % 5, 2)))
        degree[leaf] -= 1
        degree[x] -= 1
    a, b = [v for v in range(n) if degree[v] == 1]
    edges.append((a, b, Q((a + b) % 4, 3)))
    return edges


def certify(index, dist):
    """Check exact formal interface, using independently built edge cuts."""
    tree = index.tree
    cuts = []
    for child in tree.order[1:]:
        side = set()
        for v in tree.order:
            z = v
            while z != -1 and z != child:
                z = tree.parent[z]
            if z == child:
                side.add(v)
        cuts.append(side)
    paths = [{c: (d, b) for c, d, b in row} for row in index.paths]
    for c, component in index.components.items():
        children = {}
        for x in range(tree.n):
            assert (c in paths[x]) == (x in component)
            if c in paths[x]:
                d, branch = paths[x][c]
                assert d == dist[x][c]
                if branch != -1:
                    children.setdefault(branch, set()).add(x)
        assert all(len(child) <= len(component) // 2 for child in children.values())
    for x in range(tree.n):
        xanc = paths[x]
        assert len(xanc) == len(index.paths[x]) <= tree.n.bit_length()
        for y in range(tree.n):
            survivors = []
            for c, dy, by in index.paths[y]:
                if x not in index.components[c]:
                    continue
                dx, bx = xanc[c]
                if bx != -1 and bx == by:
                    continue
                survivors.append(c)
                assert dist[x][y] == dx + dy
                # Between condition used in the Lean split-distance proof.
                for side in cuts:
                    if (x in side) == (y in side):
                        assert (c in side) == (x in side)
            assert len(survivors) == 1
    return tree.n * tree.n


def run():
    rng = random.Random(734291)
    count = {"trees": 0, "selected_sets": 0, "swap_scores": 0,
             "nearest_pairs": 0, "routing_pairs": 0, "cone_queries": 0,
             "singleton_scores": 0}
    fixtures = []
    for n in range(2, 6):
        for word in product(range(n), repeat=n - 2):
            fixtures.append((n, prufer(n, word), True))
    for _ in range(70):
        n = rng.randint(6, 18)
        edges = [(v, rng.randrange(v), Q(rng.randrange(9), rng.randint(1, 5)))
                 for v in range(1, n)]
        fixtures.append((n, edges, False))
    for n, edges, exhaustive in fixtures:
        tree, dist = Tree(n, edges), distances(n, edges)
        weights = [Q((7 * v + n) % 6, 3) for v in range(n)]
        demands = [(v, w / 3) for v, w in enumerate(weights)] + [
                   (v, 2 * w / 3) for v, w in enumerate(weights)]
        facilities = list(range(n))
        index = CentroidCones(tree, facilities)
        count["routing_pairs"] += certify(index, dist)
        records = [(v, Q(rng.randrange(-3, 20), 3), Q(rng.randrange(-3, 5), 2))
                   for v in range(n)]
        actual = index.evaluate(records)
        expect = [sum((w * max(Q(0), r - dist[v][f]) for v, r, w in records), Q(0))
                  for f in facilities]
        assert actual == expect
        count["cone_queries"] += n
        choices = ([s for k in range(1, n + 1) for s in combinations(facilities, k)]
                   if exhaustive else
                   [tuple(sorted(rng.sample(facilities, rng.randint(1, n))))
                    for _ in range(12)])
        for selected in choices:
            obj = SwapScores(tree, demands, facilities, selected)
            cost = lambda ss: sum((weights[v] * min(dist[v][m] for m in ss)
                                   for v in range(n)), Q(0))
            base = cost(selected)
            assert obj.cost == base
            all_expected = []
            if len(selected) >= 2:
                near = tree.first_two(sorted(selected))
                for v in range(n):
                    assert near[v] == sorted((dist[v][m], m) for m in selected)[:2]
                    count["nearest_pairs"] += 1
            for m, row in obj.rows():
                for f, delta in zip(obj.candidates, row):
                    expected = cost((set(selected) - {m}) | {f}) - base
                    assert delta == expected, (n, edges, selected, m, f, delta, expected)
                    all_expected.append((expected, m, f))
                    count["swap_scores"] += 1
                    if len(selected) == 1:
                        count["singleton_scores"] += 1
            assert obj.best() == (min(all_expected) if all_expected else None)
            count["selected_sets"] += 1
        count["trees"] += 1
    # Empty demand, one-vertex tree, restricted facilities, all zero distances.
    for n, edges, fac, selected, demand in [
        (1, [], [0], [0], []),
        (4, [(0, 1, 0), (0, 2, 0), (0, 3, 0)], [1, 2, 3], [1, 2], [(0, 7)]),
        (5, [(0, 1, 1), (1, 2, 2), (1, 3, 3), (3, 4, 1)], [0, 2, 4], [0], []),
    ]:
        obj = SwapScores(Tree(n, edges), demand, fac, selected)
        assert all(delta == 0 for _, row in obj.rows() for delta in row)
    tiny = Tree(3, [(0, 1, Q(1, 10)), (1, 2, Q(1, 5))])
    score = SwapScores(tiny, [(0, 1), (0, 2)], [2, 1, 0], [2])
    assert score.candidates == [0, 1] and score.cost == Q(9, 10)
    assert score.best() == (Q(-9, 10), 2, 0)
    for fac, sel in [([0, 0], [0]), ([2], []), ([2], [1]), ([2], [2, 2]),
                     ([0, -1], [0]), ([0, 3], [0]), ([0, 1], [False])]:
        try:
            SwapScores(tiny, [], fac, sel)
        except ValueError:
            continue
        raise AssertionError((fac, sel))
    count["unsorted_facility_and_boundary_checks"] = "passed"
    path = Path(__file__).with_name("results.json")
    path.write_text(json.dumps(count, indent=2) + "\n")
    print(json.dumps(count, indent=2))


if __name__ == "__main__":
    run()
