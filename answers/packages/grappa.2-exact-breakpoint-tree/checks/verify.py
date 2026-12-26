"""Exact synthetic checks of contraction, subset messages and global labelling."""

from itertools import product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from breakpoint_tree import adjacencies, contract, distance, mask, solve, states, subset_message

QUARTET = ((0, 4), (1, 4), (4, 5), (2, 5), (3, 5))
SIX_LEAVES = ((0, 6), (1, 6), (6, 7), (2, 7), (7, 8), (3, 8), (8, 9), (4, 9), (5, 9))


def score(tree, labels, circular):
    return sum(distance(labels[a], labels[b], circular) for a, b in tree)


def exhaustive(tree, leaves, circular):
    internal = sorted(set(v for edge in tree for v in edge) - leaves.keys())
    n = len(next(iter(leaves.values())))
    return min(score(tree, leaves | dict(zip(internal, labels)), circular)
               for labels in product(tuple(states(n, circular)), repeat=len(internal)))


def verify_deletion():
    for circular in (False, True):
        source = tuple(states(4, circular))
        keep = lambda word, x: tuple(y for y in word if abs(y) != x)
        for first, second in product(source, repeat=2):
            old = distance(first, second, circular)
            for j in range(1, 5):
                assert distance(keep(first, j), keep(second, j), circular) <= old
    print("PASS: exhaustive four-marker deletion nonexpansion")


def verify_messages_and_exact_solutions():
    rng = random.Random(989)
    for circular in (False, True):
        source = tuple(states(4, circular))
        masks = tuple(mask(word, circular) for word in source)
        costs = [rng.randrange(10) for _ in source]
        m = 4 if circular else 3
        for x, (value, witness) in zip(masks, subset_message(masks, costs, m), strict=True):
            assert value == min(cost + m - (x & y).bit_count() for y, cost in zip(masks, costs))
            assert value == costs[witness] + m - (x & masks[witness]).bit_count()
        for tree, n, leaves_count in [(QUARTET, 3, 4), (SIX_LEAVES, 2, 6)]:
            options = tuple(states(n, circular))
            for _ in range(10):
                leaves = {i: rng.choice(options) for i in range(leaves_count)}
                expected = exhaustive(tree, leaves, circular)
                answer = solve(tree, leaves, circular, expected)
                assert answer.score == score(tree, answer.labels, circular) == expected
                assert answer.labels | leaves == answer.labels
                assert solve(tree, leaves, circular, expected - 1) is None
    print("PASS: exact subset messages and 40 exhaustive small-tree optima with certificates")


def verify_coordinate_trap():
    a = (1, -3, -2)
    leaves = {0: a, 1: (1, -2, 3), 2: (1, 3, 2), 3: a}
    start = leaves | {4: (1, 2, 3), 5: (1, 2, 3)}
    assert score(QUARTET, start, True) == 9
    for v in (4, 5):
        assert min(score(QUARTET, start | {v: state}, True)
                   for state in states(3, True)) == 9
    assert exhaustive(QUARTET, leaves, True) == 6
    assert solve(QUARTET, leaves, True).score == 6
    print("PASS: iterated strict median improvements can stop at nine when the optimum is six")


def verify_large_contraction():
    strips = [tuple(range(100 * j + 1, 100 * (j + 1) + 1)) for j in range(5)]
    templates = [(1, 2, 3, 4, 5), (1, -2, 4, 3, 5), (-1, 5, 2, 4, 3),
                 (1, 2, 3, -5, 4), (2, 3, 5, -4, 1), (1, 5, 3, 2, 4)]
    leaves = dict(enumerate(tuple(chain_word(template, strips)) for template in templates))
    for circular in (False, True):
        compression = contract(leaves, circular)
        answer = solve(SIX_LEAVES, leaves, circular)
        expected = solve(SIX_LEAVES, compression.words, circular).score
        assert len(compression.strips) == answer.reduced_markers == 5
        assert expected == answer.score == score(SIX_LEAVES, answer.labels, circular)
        for v, leaf in leaves.items():
            assert adjacencies(compression.expand(compression.words[v]), circular) == adjacencies(leaf, circular)
        assert answer.score >= compression.disagreements
    print("PASS: exact six-leaf linear and circular instances reduce 500 markers to five")


def chain_word(template, strips):
    for entry in template:
        strip = strips[abs(entry) - 1]
        yield from strip if entry > 0 else (-x for x in reversed(strip))


if __name__ == "__main__":
    verify_deletion()
    verify_messages_and_exact_solutions()
    verify_coordinate_trap()
    verify_large_contraction()
