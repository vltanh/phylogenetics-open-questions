"""Exact enumeration of affine and joint ranks, and conversion witnesses."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from metaconcepts import clade_coefficients, normalized_daughter_toll, realize_profile


@cache
def trees(n):
    if n == 1:
        return (None,)
    result = []
    for a in range(1, n // 2 + 1):
        b = n - a
        for i, left in enumerate(trees(a)):
            for j, right in enumerate(trees(b)):
                if a != b or i <= j:
                    result.append((left, right))
    return tuple(result)


@cache
def features(tree):
    if tree is None:
        return 1, Counter()
    a, left = features(tree[0])
    b, right = features(tree[1])
    counts = left + right
    counts[min(a, b), max(a, b)] += 1
    return a + b, counts


def vectors(tree, n, pairs):
    _, daughter = features(tree)
    clade = Counter()
    balance = Counter()
    for (a, b), count in daughter.items():
        clade[a + b] += count
        balance[b - a] += count
    return (tuple(daughter[pair] for pair in pairs),
            tuple(clade[s] for s in range(2, n + 1)),
            tuple(balance[d] for d in range(n - 1)))


def rank(rows):
    pivots = {}
    for row in rows:
        row = list(map(F, row))
        for i, value in enumerate(row):
            value = row[i]
            if not value:
                continue
            if i not in pivots:
                pivots[i] = [item / value for item in row]
                break
            row = [x - value * y for x, y in zip(row, pivots[i])]
    return len(pivots)


def comb(n):
    tree = None
    for _ in range(1, n):
        tree = (None, tree)
    return tree


def padded_fork(n, a, b):
    tree = (comb(a), comb(b))
    for _ in range(n - a - b):
        tree = (None, tree)
    return tree


def partitions(total, length):
    if length == 1:
        yield (total,)
        return
    for value in range(total + 1):
        for rest in partitions(total - value, length - 1):
            yield (value, *rest)


def integer_flows(n):
    current = {}

    def generate(availability, size):
        if size == 1:
            assert availability[1] == n
            yield dict(current)
            return
        pairs = [(a, size - a) for a in range(1, size // 2 + 1)]
        for allocation in partitions(availability[size], len(pairs)):
            pending = list(availability)
            for (a, b), count in zip(pairs, allocation):
                current[a, b] = count
                pending[a] += count
                pending[b] += count
            yield from generate(pending, size - 1)

    availability = [0] * (n + 1)
    availability[n] = 1
    yield from generate(availability, n)


def fractional_flow(n, rng):
    available = [F(0) for _ in range(n + 1)]
    available[n] = F(1)
    rule = {}
    expected = {}
    for s in range(n, 1, -1):
        weights = [rng.randrange(1, 6) for _ in range(s // 2)]
        for a, w in enumerate(weights, start=1):
            b = s - a
            rule[a, b] = F(w, sum(weights))
            expected[a, b] = available[s] * rule[a, b]
            available[a] += expected[a, b]
            available[b] += expected[a, b]

    @cache
    def probability(tree):
        if tree is None:
            return F(1)
        a = features(tree[0])[0]
        b = features(tree[1])[0]
        unordered_factor = 2 if a == b and tree[0] != tree[1] else 1
        return unordered_factor * rule[a, b] * probability(tree[0]) * probability(tree[1])

    sampled = Counter()
    total_mass = F(0)
    for tree in trees(n):
        mass = probability(tree)
        total_mass += mass
        for pair, count in features(tree)[1].items():
            sampled[pair] += mass * count
    assert total_mass == 1
    assert all(expected[p] == sampled[p] for p in expected)


def main():
    stats = Counter()
    rng = random.Random(261040894)
    for n in range(2, 14):
        pairs = [(a, b) for a in range(1, n // 2 + 1) for b in range(a, n - a + 1)]
        data = [vectors(t, n, pairs) for t in trees(n)]
        d_rows, c_rows, b_rows = zip(*data)
        assert rank((1, *row) for row in d_rows) == 1 + len(pairs) - (n - 1)
        assert rank((1, *row) for row in c_rows) == 1 + max(n - 3, 0)
        d_joint = rank((1, *c, *b) for c, b in zip(c_rows, b_rows)) - 1
        if n >= 6:
            assert rank((1, *row) for row in b_rows) == n - 1
            assert d_joint == 2 * n - 8
        else:
            assert d_joint == max(n - 3, 0)
        stats["ranks_checked"] += 4 if n >= 6 else 3
        stats["rooted_tree_shapes"] += len(data)
        integral = set()
        for counts in integer_flows(n):
            key = tuple(counts[p] for p in pairs)
            integral.add(key)
            reconstructed = features(realize_profile(n, counts))[1]
            assert key == tuple(reconstructed[p] for p in pairs)
        assert integral == set(d_rows)
        stats["realized_integral_profiles"] += len(integral)
        for case in range(3):
            fractional_flow(n, random.Random(6953 + 4*n + case))
            stats["fractional_flows"] += 1

        noncomb = [pair for pair in pairs if pair[0] > 1]
        for a, b in noncomb:
            _, frequency = features(padded_fork(n, a, b))
            assert all(frequency[pair] == int(pair == (a, b)) for pair in noncomb)
            stats["unit_contrast_trees"] += 1
        toll = {pair: F(rng.randrange(-9, 10), rng.randrange(1, 6)) for pair in pairs}
        offset, normalized = normalized_daughter_toll(n, toll)
        for packed in d_rows:
            assert sum(toll[p] * count for p, count in zip(pairs, packed)) == (
                offset + sum(normalized[p] * count for p, count in zip(pairs, packed)))
            stats["normalized_daughter_scores"] += 1

        for i in range(12):
            if i < 6:
                g = [F(rng.randrange(-5, 9), 2) for _ in range(n - 1)]
            else:
                sq, par, cst, end = (F(rng.randrange(-5, 9), 2) for _ in range(4))
                g = [sq*d*d + par*(-1)**d + cst + (end if d == n - 2 else 0)
                     for d in range(n - 1)]
            evaluated = [sum(x * y for x, y in zip(row, g)) for row in b_rows]
            coefficient = clade_coefficients(n, g)
            independently_possible = rank((*c, e) for c, e in zip(c_rows, evaluated)) == 1 + max(n - 3, 0)
            assert (coefficient is not None) == independently_possible
            if coefficient is not None:
                assert evaluated == [sum(row[s-2] * coefficient[s] for s in range(2, n+1))
                                     for row in c_rows]
            stats["coefficient_cases"] += 1
        assert (clade_coefficients(n, range(n - 1)) is not None) == (n < 6)
    print(json.dumps(dict(stats), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
