"""Replay the five-leaf witnesses and the rational confidence intervals."""

from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path

LEAVES = tuple(range(5))
PAIRS = tuple(combinations(LEAVES, 2))
FIVE_LEAF_TREES = [(a, b) for a, b in combinations(PAIRS, 2) if not set(a) & set(b)]
TARGET = ((0, 2), (1, 3))


def witness(values):
    d = dict(zip(PAIRS, values))

    def distance(a, b):
        return 0 if a == b else d[tuple(sorted((a, b)))]

    def score(tree):
        center = next(i for i in LEAVES if i not in tree[0] and i not in tree[1])
        return sum(d[pair] * (4 if pair in tree else 2 if center in pair else 1) for pair in PAIRS)

    profiles = sorted((score(tree), tree) for tree in FIVE_LEAF_TREES)
    assert profiles[0][0] < profiles[1][0]
    rows = {i: sum(distance(i, j) for j in LEAVES) for i in LEAVES}
    first = sorted((3 * d[a, b] - rows[a] - rows[b], (a, b)) for a, b in PAIRS)
    assert first[0][0] < first[1][0]
    a, b = first[0][1]
    other = [i for i in LEAVES if i not in (a, b)]
    quartet = sorted((2 * distance(i, j) + distance(a, k) + distance(b, k) - distance(a, b), (i, j))
                     for i, j in combinations(other, 2) for k in other if k not in (i, j))
    assert quartet[0][0] < quartet[1][0]
    return profiles[0][1], tuple(sorted(((a, b), quartet[0][1])))


def rounding_error(n):
    dimension = n * (n - 1) // 2
    # Normal tail, normalization of the truncated density, and midpoint error.
    return dimension * (F(1, 2**40) + 16 * (F(1, 2**20) + F(1, 2**22)))


def tolerance(count):
    scale = 10**6
    squared = (10 * scale**2 + count - 1) // count
    radius = isqrt(squared)
    if radius**2 < squared:
        radius += 1
    tolerance = F(radius, scale)
    assert 2 * count * tolerance**2 >= 20
    return tolerance


def intervals(path):
    lines = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    n, samples, unresolved = lines[0]
    assert n == (8 if path.name.endswith("-8.txt") else 7)
    assert unresolved + sum(resolved for _, _, resolved, _ in lines[1:]) == samples
    expected = {20: 630, 31: 315} if n == 7 else {20: 5040, 30: 2520, 31: 2520, 42: 315}
    assert {shape: count for shape, count, _, _ in lines[1:]} == expected
    error = rounding_error(n)
    result = {}
    for shape, _, resolved, successes in lines[1:]:
        assert 0 <= successes <= resolved
        q_mass_lower = F(resolved, samples) - tolerance(samples)
        assert q_mass_lower > error
        conditional_error = tolerance(resolved) + error / (q_mass_lower - error)
        low = F(successes, resolved + unresolved) - conditional_error
        high = F(successes + unresolved, resolved) + conditional_error
        result[shape] = (max(0, low), min(1, high))
    return result


def enclose_decimal(value, *, upper):
    scale = 10**5
    rounded = value * scale
    numerator = rounded.numerator
    if upper:
        numerator += rounded.denominator - 1
    digits = numerator // rounded.denominator
    return f"{digits // scale}.{digits % scale:05d}"


if __name__ == "__main__":
    mismatch = [12, 4, 3, 2, 4, 1, 6, 12, 9, 3]
    agreement = [4, 1, 4, 3, 4, 2, 3, 4, 3, 3]
    assert witness(mismatch) == (TARGET, ((0, 4), (1, 2)))
    assert witness(agreement) == (TARGET, TARGET)
    shapes = 0
    files = sorted(Path(__file__).parent.glob("orthant-?.txt"))
    files += sorted(Path(__file__).parent.glob("quotient-?.txt"))
    assert len(files) == 4
    for path in files:
        bounds = intervals(path)
        assert all(bounds[20][1] < lo for shape, (lo, _) in bounds.items() if shape != 20)
        shapes += len(bounds)
        print(path.stem)
        for shape, (lo, hi) in bounds.items():
            print(f"  {shape}: [{enclose_decimal(lo, upper=False)}, {enclose_decimal(hi, upper=True)}]")
    assert F(4 * shapes, 2**20) < F(1, 16384)
    print("Checked both witnesses and the four comparisons, with simultaneous failure bound < 1/16384.")
