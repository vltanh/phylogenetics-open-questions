"""Verify exact false splits, basin frequencies and quartet guards on synthetic trees."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from random import Random

from solve import exact_outcomes, initial_state, key, options, sample_outcome, split


def distances(arcs, leaves, weights):
    graph = defaultdict(dict)
    for i, j in arcs:
        graph[i][j] = graph[j][i] = weights[key(i, j)]
    result = {}
    for a, b in combinations(leaves, 2):
        queue = [a]
        found = {a: Fraction(0)}
        for i in queue:
            if i == b:
                result[a, b] = found[i]
                break
            for j, w in graph[i].items():
                if j not in found:
                    queue.append(j)
                    found[j] = found[i] + w
    return result


def true_splits(arcs, leaves):
    graph = defaultdict(set)
    for i, j in arcs:
        graph[i].add(j)
        graph[j].add(i)
    found = set()
    for a, b in arcs:
        queue = [a]
        in_side = {a}
        for i in queue:
            for j in graph[i] - in_side - {b}:
                queue.append(j)
                in_side.add(j)
        side = in_side & set(leaves)
        if 1 < len(side) < len(leaves) - 1:
            found.add(split(side, leaves))
    return frozenset(found)


def caterpillar(n):
    leaves = tuple(range(n))
    inner = tuple(range(n, 2*n - 2))
    path = tuple(zip(inner, inner[1:]))
    arcs = path + ((0, inner[0]), (1, inner[0]), (n-2, inner[-1]), (n-1, inner[-1]))
    arcs += tuple(zip(leaves[2:-2], inner[1:-1]))
    middle = [n**j for j in range(len(path) - 2)]
    heavy = n * (1 + sum(middle))
    weights = dict.fromkeys(arcs, 1)
    weights.update(zip(path, [heavy, *middle, heavy]))
    return tuple(key(a,b) for a,b in arcs), leaves, {key(a,b): w for (a,b),w in weights.items()}


def check_caterpillars():
    for n in range(6, 27):
        arcs, leaves, weights = caterpillar(n)
        state = initial_state(leaves, distances(arcs, leaves, weights))
        pairs, _ = options(state, None)
        assert pairs == {(0, 1): 2, (2, 3): n - 4, (n-2, n-1): 2}
        assert (2, 3) not in true_splits(arcs, leaves)
        if n <= 8:
            for method in ("nj", "bionj"):
                outcomes = exact_outcomes(state, method)
                assert sum(outcomes.values()) == 1
                assert sum(prob for (splits, _), prob in outcomes.items() if (2, 3) in splits
                           ) >= Fraction(n - 4, n)
                if n == 6:
                    assert sum(prob for (splits, _), prob in outcomes.items()
                               if splits == true_splits(arcs, leaves)) == Fraction(2, 3)
                    assert len(outcomes) > 1
                assert exact_outcomes(state, method, margin=0) == {
                    (true_splits(arcs, leaves), True): Fraction(1)}


def check_perturbations():
    rng = Random(34087)
    for n in range(6, 14):
        arcs, leaves, weights = caterpillar(n)
        exact = distances(arcs, leaves, weights)
        for _ in range(20):
            noisy = {ab: d + Fraction(rng.randint(-9, 9), 20) for ab, d in exact.items()}
            state = initial_state(leaves, noisy)
            expected = true_splits(arcs, leaves)
            for method in ("nj", "bionj"):
                assert sample_outcome(state, rng, method, margin=0) == (expected, True)
            small_noise = {ab: d + Fraction(rng.randint(-4, 4), 20)
                           for ab, d in exact.items()}
            state = initial_state(leaves, small_noise)
            assert sample_outcome(state, rng, margin=Fraction(4, 5)) == (expected, True)


def check_small():
    # Generate every labelled binary tree by adding the next leaf on an edge.
    rng = Random(62112)
    shapes = [((0, -1), (1, -1), (2, -1))]
    count = 0
    for n in (4, 5):
        new_shapes = []
        for tree in shapes:
            for u, v in tree:
                h = -(n - 2)
                new_shapes.append(tuple(e for e in tree if e != (u, v)) +
                                  ((u, h), (v, h), (n-1, h)))
        shapes = new_shapes
        for arcs in shapes:
            leaves = tuple(range(n))
            for _ in range(10):
                w = {key(a, b): rng.randint(1, 20) for a, b in arcs}
                truth = true_splits(arcs, leaves)
                state = initial_state(leaves, distances(arcs, leaves, w))
                for method in ("nj", "bionj"):
                    assert exact_outcomes(state, method) == {(truth, False): Fraction(1)}
                count += 1
    return count


if __name__ == "__main__":
    check_caterpillars()
    check_perturbations()
    print(f"Checked {check_small()} small additive trees, 21 caterpillars and 320 noisy matrices.")
