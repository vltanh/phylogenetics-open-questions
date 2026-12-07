"""Exhaustive count-law checks and independent JC69 pruning checks."""
from collections import Counter, deque
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from math import comb
from pathlib import Path

import numpy as np

package = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("experiment", package / "code/experiment.py")
model = module_from_spec(spec)
spec.loader.exec_module(model)


def trees(n):
    if n == 4:
        for split in model.SPLITS:
            a, b, c, d = split
            yield {a: {-1}, b: {-1}, c: {-2}, d: {-2},
                   -1: {a, b, -2}, -2: {c, d, -1}}
        return
    for old in trees(n - 1):
        for x, neighbors in old.items():
            for y in neighbors:
                if x >= y:
                    continue
                new = {v: adjacent.copy() for v, adjacent in old.items()}
                node, leaf = 2 - n, n - 1
                new[x].remove(y)
                new[y].remove(x)
                new[x].add(node)
                new[y].add(node)
                new[node] = {x, y, leaf}
                new[leaf] = {node}
                yield new


def path_to(tree, a, b):
    pending = deque([(a, ())])
    seen = {a}
    while pending:
        node, previous = pending.popleft()
        current = (*previous, node)
        if node == b:
            return current
        for u in tree[node] - seen:
            pending.append((u, current))
            seen.add(u)
    raise AssertionError("tree disconnected")


def focal_arms(tree):
    retained = set()
    for a, b in combinations(range(4), 2):
        path = path_to(tree, a, b)
        retained.update(tuple(sorted(edge)) for edge in zip(path, path[1:]))
    graph = {x: {y for y in tree[x] if tuple(sorted((x, y))) in retained}
             for x in tree}
    counts, nodes = [], []
    for tip in range(4):
        prev, current = tip, next(iter(graph[tip]))
        length = 1
        while len(graph[current]) == 2:
            prev, current = current, next(iter(graph[current] - {prev}))
            length += 1
        assert len(graph[current]) == 3
        counts.append(length)
        nodes.append(current)
    assert len(set(nodes)) == 2
    shape = tuple(i for i in range(4) if nodes[i] == nodes[0])
    central = len(retained) - sum(counts)
    return shape, (*counts, central)


def next_count_law(law, n):
    output = Counter()
    for lengths, p in law.items():
        output[lengths] += p * (1 - Fraction(sum(lengths), 2*n - 3))
        for j, count in enumerate(lengths):
            new = tuple(x + (i == j) for i, x in enumerate(lengths))
            output[new] += p * Fraction(count, 2*n - 3)
    return +output


def check_count_law():
    law = {(1, 1, 1, 1, 1): Fraction(1)}
    checked = 0
    for n in range(4, 9):
        actual = Counter(focal_arms(tree) for tree in trees(n))
        how_many = actual.total()
        for pair in ((0, 1), (0, 2), (0, 3)):
            assert {m: Fraction(count, how_many) for (shape, m), count in actual.items()
                    if shape == pair} == {m: p / 3 for m, p in law.items()}
        totals = Counter()
        for arm_lengths, mass in law.items():
            totals[sum(arm_lengths)] += mass
        for arm_lengths, mass in law.items():
            s = sum(arm_lengths)
            assert mass == totals[s] / comb(s - 1, 4)
        law = next_count_law(law, n)
        checked += how_many
    return checked


def transition(signal, x, y):
    return (signal if x == y else 0) + (1 - signal) / 4


def check_pattern_code():
    for split, poly in zip(model.SPLITS, model.POLYNOMIALS):
        for correlations in ((0.3, 0.6, 0.9, 0.1, 0.75), (0.99, 0.97, 0.95, 0.98, 0.99)):
            exact = Counter()
            for x in product(range(4), repeat=4):
                exact[model.canonical_pattern(x)] += sum(
                    transition(correlations[4], a, b) / 4 *
                    np.prod([transition(correlations[i], a if i in split[:2] else b, x[i])
                             for i in range(4)])
                    for a, b in product(range(4), repeat=2))
            p, jac = model.p_and_gradient(np.array(correlations), poly, True)
            assert np.allclose(p, [exact[c] for c in model.CLASSES], atol=1e-12)
            assert np.allclose(p.sum(), 1)
            for i in range(5):
                direction = np.eye(5)[i] * 1e-6
                diff = (model.p_and_gradient(correlations + direction, poly, False) -
                        model.p_and_gradient(correlations - direction, poly, False)) / 2e-6
                assert np.allclose(jac[:, i], diff, atol=1e-9)


def check_probability_floor():
    correlations = np.full(5, 1 - 1e-8)
    for coefficients in model.POLYNOMIALS:
        empirical = np.zeros(len(model.CLASSES))
        empirical[model.CLASSES.index((0, 1, 2, 3))] = 1
        score, gradient = model.objective(correlations, coefficients, empirical)
        assert np.isclose(score, -np.log(1e-15))
        assert np.array_equal(gradient, np.zeros(5))


if __name__ == "__main__":
    checked = check_count_law()
    assert checked == 11463
    check_pattern_code()
    check_probability_floor()
    print(f"Checked {checked} enumerated trees, six pruning distributions and their gradients.")
