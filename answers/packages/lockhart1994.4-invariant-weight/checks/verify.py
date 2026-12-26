"""Exact fitting algorithm and rational checks for the manuscript."""

import json
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from random import Random


@dataclass
class Interval:
    lower: F
    upper: F
    upper_open: bool = True
    empty: bool = False

    def impose(self, offset, slope):
        """Intersect with offset + slope * weight >= 0."""
        if slope > 0:
            self.lower = max(self.lower, -offset / slope)
        elif slope < 0:
            cap = -offset / slope
            if cap < self.upper:
                self.upper, self.upper_open = cap, False
        elif offset < 0:
            self.empty = True

    def contains(self, weight):
        return (not self.empty and self.lower <= weight <= self.upper
                and (weight != self.upper or not self.upper_open))


def at(s, i, j):
    return s[min(i, j), max(i, j)]


def pairings(quartet):
    a, b, c, d = quartet
    return (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))


def quartet_lines(s, quartet):
    return tuple((s[x] * s[y], -s[x] - s[y]) for x, y in pairings(quartet))


def evaluate(line, weight):
    offset, slope = line
    return offset + slope * weight


def passes(lines, weight):
    values = sorted(evaluate(line, weight) for line in lines)
    return values[0] == values[1]


def feasible_weights(n, s):
    """Return an Interval or a sorted tuple of isolated weights, possibly empty."""
    interval = Interval(F(0), min(s.values()))
    for triple in combinations(range(n), 3):
        for j in triple:
            i, k = (leaf for leaf in triple if leaf != j)
            x, y, z = at(s, i, j), at(s, j, k), at(s, i, k)
            interval.impose(z - x * y, x + y - z - 1)
    candidates = None
    for quartet in combinations(range(n), 4):
        lines = quartet_lines(s, quartet)
        distinct = set(lines)
        if len(distinct) == 2:
            common = next(line for line in distinct if lines.count(line) == 2)
            other = next(line for line in distinct if line != common)
            interval.impose(other[0] - common[0], other[1] - common[1])
        elif len(distinct) == 3 and candidates is None:
            candidates = {(a - c) / (d - b)
                          for (a, b), (c, d) in combinations(lines, 2) if b != d}
    if not interval.contains(interval.lower):
        return ()
    if candidates is None:
        return interval
    survivors = {c for c in candidates if interval.contains(c)}
    for quartet in combinations(range(n), 4):
        lines = quartet_lines(s, quartet)
        survivors = {c for c in survivors if passes(lines, c)}
    return tuple(sorted(survivors))


def check_membership(n, s, weight, strict=False):
    """Independent multiplicative criterion with all denominators retained."""
    if not 0 <= weight < min(s.values()):
        return False
    u = {pair: (value - weight) / (1 - weight) for pair, value in s.items()}
    for i, j, k in combinations(range(n), 3):
        x, y, z = sorted((u[i, j], u[i, k], u[j, k]))
        if y * z > x or (strict and y * z == x):
            return False
    for quartet in combinations(range(n), 4):
        a, b, c = sorted(u[x] * u[y] for x, y in pairings(quartet))
        if a != b or (strict and b == c):
            return False
    return True


def fives():
    for center in range(5):
        yield from pairings(tuple(k for k in range(5) if k != center))


def observations(pendants, cherries, arms, weight):
    side = {leaf: arm for cherry, arm in zip(cherries, arms) for leaf in cherry}
    result = {}
    for i, j in combinations(range(len(pendants)), 2):
        along = F(1) if (i, j) in cherries else side.get(i, F(1)) * side.get(j, F(1))
        result[i, j] = weight + (1 - weight) * pendants[i] * pendants[j] * along
    return result


def determinant(s, a, b, i, j, k):
    x, y, z = (at(s, a, leaf) for leaf in (i, j, k))
    u, v, w = (at(s, b, leaf) for leaf in (i, j, k))
    return (x - z) * (v - w) - (y - z) * (u - w)


def coefficients(s, a, b, i, j):
    x, y = at(s, a, i), at(s, a, j)
    u, v = at(s, b, i), at(s, b, j)
    return x * v - y * u, x + v - y - u


def recover_five(s):
    outside = {pair: tuple(i for i in range(5) if i not in pair)
               for pair in combinations(range(5), 2)}
    cherry = min(outside, key=lambda pair: abs(determinant(s, *pair, *outside[pair])))
    numerator, slope = max((coefficients(s, *cherry, i, j)
                            for i, j in combinations(outside[cherry], 2)),
                           key=lambda values: abs(values[1]))
    if not slope:
        raise ValueError('all three slopes vanish for the selected pair')
    return cherry, max(F(), min(F(1), numerator / slope))


def recover_compositions(joints):
    matrix = next(iter(joints.values()))
    alphabet = range(len(matrix))
    ratios = [F(1)]
    for a in alphabet[1:]:
        b = next(b for b in alphabet if b not in (0, a))
        ratios.append(matrix[a][b] / matrix[0][b])
    pi = [r / sum(ratios) for r in ratios]
    marginal = [sum(row) for row in matrix]
    s = {pair: 1 - m[0][1] / (pi[0] * pi[1]) for pair, m in joints.items()}
    return pi, marginal, s


def quartet_example():
    s = observations((F(4, 5), F(7, 10), F(1, 5), F(3, 5)), ((0, 1), (2, 3)),
                     (F(9, 10), F(1)), F(1, 5))
    assert list(s.values()) == [F(x, 625) for x in (405, 197, 341, 188, 314, 185)]
    candidates = feasible_weights(4, s)
    assert candidates == (F(1, 5), F(10817, 38125))
    splits = []
    for c in candidates:
        assert check_membership(4, s, c, strict=True)
        lines = quartet_lines(s, (0, 1, 2, 3))
        values = [evaluate(line, c) for line in lines]
        splits.append(values.index(max(values)))
    assert splits == [0, 1]
    return [str(c) for c in candidates]


def filtered_example():
    r = (F(1, 10), F(4, 5), F(3, 5), F(2, 5))
    z = F(7, 10)

    def transition(x, y, retention):
        return retention * (x == y) + (1 - retention) / 4

    def pattern(a, b, c, d):
        return sum(transition(x, a, r[0]) * transition(x, b, r[1]) * transition(x, y, z)
                   * transition(y, c, r[2]) * transition(y, d, r[3]) / 4
                   for x, y in product(range(4), repeat=2))

    full = {column: pattern(*column) for column in product(range(4), repeat=4)}
    assert sum(full.values()) == 1
    informative = {column: p for column, p in full.items() if sorted(column.count(i)
                   for i in range(4)) == [0, 0, 2, 2]}
    assert len(informative) == 36
    total = sum(informative.values())
    weights = [sum(p for column, p in informative.items() if column[0] == column[i]) / total
               for i in range(1, 4)]
    assert weights == [F(x, 37147) for x in (12933, 9657, 14557)]
    assert min(weights) > F(1, 4) and weights[2] > max(weights[:2])
    for i, j in combinations(range(4), 2):
        w = weights[i + j - 1] if i == 0 else weights[5 - i - j]
        s = (4 * w - 1) / 3
        for a, b in product(range(4), repeat=2):
            observed = sum(p for column, p in informative.items()
                           if (column[i], column[j]) == (a, b)) / total
            assert observed == (s * (a == b) + (1 - s) / 4) / 4
    for index in range(3):
        sample = ((0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0))[index]
        assert 12 * full[sample] / total == weights[index]
    return [str(w) for w in weights]


def run():
    results = {'ambiguous_four_taxon_weights': quartet_example(),
               'conditional_split_weights': filtered_example()}
    pendant = tuple(F(a, b) for a, b in ((2, 3), (3, 5), (5, 7), (7, 11), (11, 13)))
    arms = (F(13, 17), F(17, 19))
    weight = F(1, 5)
    rng = Random(610)
    perturbations = separate_compositions = 0
    for cherries in fives():
        s = observations(pendant, cherries, arms, weight)
        assert feasible_weights(5, s) == (weight,)
        d = {}
        slopes = {}
        for a, b in combinations(range(5), 2):
            i, j, k = (leaf for leaf in range(5) if leaf not in (a, b))
            d[a, b] = abs(determinant(s, a, b, i, j, k))
            slopes[a, b] = max(abs(coefficients(s, a, b, x, y)[1])
                               for x, y in combinations((i, j, k), 2))
        assert {pair for pair, value in d.items() if not value} == set(cherries)
        delta = min(value for value in d.values() if value)
        beta = min(slopes[pair] for pair in cherries)
        assert beta > 0 and recover_five(s)[1] == weight
        for states in range(3, 7):
            counts = list(range(1, states + 1))
            pi = [F(v, sum(counts)) for v in counts]
            frozen = list(reversed(pi))
            joints = {}
            for pair, retention in s.items():
                variable_q = (retention - weight) / (1 - weight)
                joints[pair] = [
                    [(1 - weight) * (variable_q * pi[i] * (i == j)
                                     + (1 - variable_q) * pi[i] * pi[j])
                     + weight * frozen[i] * (i == j) for j in range(states)]
                    for i in range(states)]
            recovered_pi, marginal, recovered_s = recover_compositions(joints)
            assert recovered_pi == pi and recovered_s == s
            recovered_weight = recover_five(recovered_s)[1]
            assert [(m - (1 - recovered_weight) * p) / recovered_weight
                    for p, m in zip(pi, marginal)] == frozen
            separate_compositions += 1
        epsilon = min(delta / 32, beta / 8)
        for _ in range(16):
            empirical = {pair: max(F(), min(F(1), value + epsilon * rng.randint(-3, 3) / 3))
                         for pair, value in s.items()}
            cherry, estimate = recover_five(empirical)
            assert cherry in cherries
            assert abs(estimate - weight) <= 8 * epsilon / (beta - 4 * epsilon)
            perturbations += 1
    results.update(five_leaf_topologies=15, rational_perturbations=perturbations,
                   separate_composition_cases=separate_compositions)

    datasets = []
    for _ in range(60):
        n = rng.randrange(2, 7)
        datasets.append((n, {pair: F(rng.randrange(1, 20), 20) for pair in combinations(range(n), 2)}))
    datasets.append((5, {(0, 1): F(4, 5), (3, 4): F(3, 4), **{
        pair: F(3, 5) for pair in combinations(range(5), 2) if pair not in [(0, 1), (3, 4)]}}))
    comparisons = 0
    for n, s in datasets:
        feasible = feasible_weights(n, s)
        grid = {F(k, 80) for k in range(81)}
        for quartet in combinations(range(n), 4):
            for (a, b), (c, d) in combinations(quartet_lines(s, quartet), 2):
                if b != d:
                    grid.add((a - c) / (d - b))
        for t in grid:
            obtained = feasible.contains(t) if isinstance(feasible, Interval) else t in feasible
            assert obtained == check_membership(n, s, t)
            comparisons += 1
    clock = feasible_weights(*datasets[-1])
    assert isinstance(clock, Interval) and (clock.lower, clock.upper, clock.upper_open) == (0, F(3, 5), True)
    results['exact_compatibility_comparisons'] = comparisons
    return results


if __name__ == '__main__':
    output = json.dumps(run(), indent=2, sort_keys=True) + '\n'
    path = Path(__file__).with_name('results.json')
    if path.exists():
        assert path.read_text() == output
    print(output, end='')
