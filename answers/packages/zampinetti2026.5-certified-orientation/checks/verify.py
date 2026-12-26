"""Compare the guard selector with all probe subsets and an exact LCA oracle."""

from fractions import Fraction as Q
from itertools import combinations, product
import random

from orient import Backbone, certify, certify_provider, choose_guards, maximal_guards


def subsets(items):
    items = tuple(items)
    for n in range(len(items) + 1):
        yield from combinations(items, n)


def root_path(tree, u):
    path = [u]
    while u != tree.root:
        u = tree.parent[u]
        path.append(u)
    return path


def independent_score(tree, point, leaf):
    child, depth = point
    a, b = root_path(tree, child), root_path(tree, leaf)
    if child in b:
        return depth
    return tree.depth[next(v for v in a if v in b)]


def actual_direction(tree, centroid, point):
    ancestry = root_path(tree, point[0])
    if centroid not in ancestry or ancestry[0] == centroid:
        return "up"
    return ancestry[ancestry.index(centroid) - 1]


def check_tree(tree, centroid, errors, costs, rng):
    h = tree.depth[centroid]
    thresholds = {h + 2 * value for value in errors.values()}
    points = []
    for v, u in tree.parent.items():
        if u == v:
            continue
        down, up = tree.depth[u], tree.depth[v]
        cuts = sorted(c for c in thresholds if down < c < up)
        markers = [down, *cuts, up]
        for value in cuts + [(a + b) / 2 for a, b in zip(markers, markers[1:])]:
            points.append((v, value, rng.randrange(1, 7)))
    parts = {probe: set() for probe in errors}
    for i, (v, depth, _) in enumerate(points):
        for probe, err in errors.items():
            value = independent_score(tree, (v, depth), probe)
            assert value == tree.score((v, depth), probe)
            if value > h + 2 * err:
                parts[probe].add(i)

    def coverage(panel):
        return set().union(*(parts[probe] for probe in panel))

    panels = list(subsets(errors))
    attainable = coverage(errors)
    guards = maximal_guards(tree, centroid, errors, costs)
    selected = [guard.leaf for guard in guards]
    assert coverage(selected) == attainable
    assert sum(costs[a] for a in selected) == min(
        sum(costs[a] for a in panel) for panel in panels if coverage(panel) == attainable
    )
    for budget in range(len(guards) + 1):
        used = choose_guards(tree, centroid, errors, costs=costs, budget=budget, targets=points)
        mass = sum(points[i][2] for i in coverage([guard.leaf for guard in used]))
        assert mass == max(sum(points[i][2] for i in coverage(panel))
                           for panel in panels if len(panel) <= budget)

    calls = 0
    for v, depth, _ in points:
        point = (v, depth)
        truth = actual_direction(tree, centroid, point)
        clean = {leaf: independent_score(tree, point, leaf) for leaf in errors}
        cover = any(clean[guard.leaf] > h + 2 * guard.error for guard in guards)
        for corners in product((-1, 1), repeat=len(guards)):
            noise = {guard.leaf: sign * guard.error
                     for guard, sign in zip(guards, corners, strict=True)}
            prediction, _, _ = certify(tree, centroid, guards, lambda a: clean[a] + noise[a])
            assert prediction in (None, truth)
            if cover:
                assert prediction == truth
            calls += 1

        if truth != "up" and not cover:
            # The same neutral observations match a shallow opposite placement.
            other = next(u for u in tree.children[centroid] if u != truth)
            tiny = min(min(errors.values()), (tree.depth[other] - h) / 2)
            for guard in guards:
                neutral = h + guard.error
                opposite = independent_score(tree, (other, h + tiny), guard.leaf)
                assert abs(neutral - opposite) <= guard.error
                assert abs(neutral - clean[guard.leaf]) <= guard.error
    return calls, len(panels)


def examples():
    rng = random.Random(20261204)
    observations = subsets_checked = 0
    for _ in range(45):
        edges = [(0, 1, 4), (1, 2, Q(rng.randrange(1, 9), 4)),
                 (1, 3, Q(rng.randrange(1, 9), 4))]
        tips = [2, 3]
        for _ in range(rng.randrange(6)):
            n = len(edges) + 1
            split = tips.pop(rng.randrange(len(tips)))
            edges.extend([(split, n, Q(rng.randrange(1, 9), 4)),
                          (split, n + 1, Q(rng.randrange(1, 9), 4))])
            tips.extend([n, n + 1])
        tree = Backbone(0, edges)
        errors = {leaf: Q(rng.randrange(1, 13), 4) for leaf in tips}
        costs = {leaf: rng.randrange(1, 9) for leaf in tips}
        obs, panels = check_tree(tree, 1, errors, costs, rng)
        observations += obs
        subsets_checked += panels
    return observations, subsets_checked


def source_example():
    tree = Backbone(0, [(0, 1, 1), (1, 2, Q(1, 4)), (2, 3, Q(1, 4)),
                        (2, 4, 10), (1, 5, 5)])
    point, x_depth = (4, Q(4)), Q(5)
    assert tree.depth[3] + x_depth - 2 * tree.score(point, 3) < (
        tree.depth[4] + x_depth - 2 * tree.score(point, 4)
    )
    estimates = {3: Q(1, 2), 4: Q(3), 5: Q(1)}
    native_cross = Q(7, 4)
    assert estimates[3] < estimates[5] < native_cross
    guards = maximal_guards(tree, 1, {3: 1, 4: 1, 5: 1})
    assert {guard.leaf for guard in guards} == {4, 5}

    class Provider:
        def __init__(self):
            self.probes = []

        def dist(self, taxon, leaf):
            self.probes.append((taxon, leaf))
            return estimates[leaf], 0

    provider = Provider()
    assert certify_provider(tree, 1, guards, provider, "x") == (2, 4, 1)
    assert provider.probes == [("x", 4)]


if __name__ == "__main__":
    observations, subsets_checked = examples()
    source_example()
    print(f"45 weighted trees, {subsets_checked} possible probe panels, {observations} error corners")
    print("Exact nearest-distance failure and certified SRNJ provider case passed")
