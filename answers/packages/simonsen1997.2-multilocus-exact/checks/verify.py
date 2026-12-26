"""Exact rational genealogy transforms from finite lineage-type chains."""

from argparse import ArgumentParser
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from json import dumps, loads
from pathlib import Path


def unresolved(state):
    """The loci with at least two currently visible ancestral lineages."""
    once, multiple = 0, 0
    for lineage in state:
        multiple |= once & lineage
        once |= lineage
    return multiple


def reflect(state, loci):
    return tuple(sorted(int(f"{mask:0{loci}b}"[::-1], 2) for mask in state))


def events(state, loci, compact):
    def normalize(lineages):
        open_loci = unresolved(lineages)
        if not open_loci:
            return ()
        if compact:
            lineages = [lineage & open_loci for lineage in lineages if lineage & open_loci]
        return tuple(sorted(lineages))

    transitions = Counter()
    for i, j in combinations(range(len(state)), 2):
        others = [lineage for t, lineage in enumerate(state) if t not in (i, j)]
        transitions[normalize([*others, state[i] | state[j]]), None] += 1
    for k, lineage in enumerate(state):
        rest = state[:k] + state[k + 1 :]
        for boundary in range(loci - 1):
            left_mask = (1 << (boundary + 1)) - 1
            left, right = lineage & left_mask, lineage & ~left_mask
            if left and right:
                transitions[normalize([*rest, left, right]), boundary] += 1
    return transitions


@lru_cache(maxsize=None)
def graph(sample, loci, *, compact=True, first_only=False, mirror=False):
    root = ((1 << loci) - 1,) * sample
    valid = unresolved(root)
    queue = deque([root])
    outgoing = {root: None}
    while queue:
        state = queue.popleft()
        row = Counter()
        for (new, boundary), count in events(state, loci, compact).items():
            if mirror:
                new = min(new, reflect(new, loci))
            row[new, boundary] += count
        outgoing[state] = row
        for new, _ in row:
            if not new or (first_only and unresolved(new) != valid) or new in outgoing:
                continue
            outgoing[new] = None
            queue.append(new)
    return outgoing


def system(sample, rates, *, compact=True, first_only=False, mirror=False):
    if mirror and tuple(rates) != tuple(reversed(rates)):
        raise ValueError("Reflection requires symmetric rates")
    data = graph(sample, len(rates) + 1, compact=compact, first_only=first_only, mirror=mirror)
    states = tuple(data)
    index = {state: i for i, state in enumerate(states)}
    matrix = [[Fraction(0) for _ in states] for _ in states]
    boundary_rows = [Counter() for _ in states]
    for i, state in enumerate(states):
        for (new, boundary), multiplicity in data[state].items():
            rate = multiplicity * (1 if boundary is None else rates[boundary])
            matrix[i][i] += rate
            if new in index:
                matrix[i][index[new]] -= rate
            else:
                boundary_rows[i][unresolved(state) ^ unresolved(new)] += rate
    return states, matrix, boundary_rows


class RationalSystem:
    def __init__(self, matrix):
        self.rows = [row.copy() for row in matrix]
        self.order = list(range(len(matrix)))
        for col in range(len(matrix)):
            pivot = next(i for i in range(col, len(matrix)) if self.rows[i][col])
            self.rows[col], self.rows[pivot] = self.rows[pivot], self.rows[col]
            self.order[col], self.order[pivot] = self.order[pivot], self.order[col]
            top = self.rows[col]
            for i in range(col + 1, len(matrix)):
                row = self.rows[i]
                if not row[col]:
                    continue
                multiplier = row[col] / top[col]
                row[col] = multiplier
                for j in range(col + 1, len(matrix)):
                    if top[j]:
                        row[j] -= multiplier * top[j]

    def solve(self, rhs):
        values = [Fraction(rhs[i]) for i in self.order]
        for i, row in enumerate(self.rows):
            values[i] -= sum(row[j] * values[j] for j in range(i) if row[j])
        for i in reversed(range(len(self.rows))):
            row = self.rows[i]
            numerator = values[i] - sum(row[j] * values[j] for j in range(i + 1, len(row)) if row[j])
            values[i] = numerator / row[i]
        return values


def separate_heights(sample, rates, power, *, compact=True):
    states, matrix, _ = system(sample, rates, compact=compact)
    masks = tuple(unresolved(state) for state in states)
    solver = RationalSystem(matrix)

    @lru_cache(maxsize=None)
    def compute(exponents):
        if not any(exponents):
            return [Fraction(1)] * len(states)
        right = [Fraction(0)] * len(states)
        for i, exponent in enumerate(exponents):
            if exponent:
                predecessor = (*exponents[:i], exponent - 1, *exponents[i + 1 :])
                for j, value in enumerate(compute(predecessor)):
                    if masks[j] & (1 << i):
                        right[j] += exponent * value
        return solver.solve(right)

    return compute(tuple(power))[0]


def laplace(sample, rates, args, *, compact=True):
    states, matrix, boundary = system(sample, rates, compact=compact)
    for i, state in enumerate(states):
        mask = unresolved(state)
        matrix[i][i] += sum(value for j, value in enumerate(args) if mask & (1 << j))
    return RationalSystem(matrix).solve([sum(row.values()) for row in boundary])[0]


def first_resolution(sample, rates, *, mirror=False):
    states, matrix, boundary = system(sample, rates, first_only=True, mirror=mirror)
    solver = RationalSystem(matrix)
    full = (1 << (len(rates) + 1)) - 1
    masks = (full,) if mirror else range(1, full + 1)
    return {mask: solver.solve([row[mask] for row in boundary])[0] for mask in masks}


def spatial_markov_mass(left, right):
    left_states, a, left_rates = system(2, (left,), first_only=True)
    right_states, b, right_rates = system(2, (right,), first_only=True)
    cartesian = tuple(product(range(len(left_states)), range(len(right_states))))
    matrix = [
        [a[i][u] * (j == v) + b[j][v] * (i == u) - (i == u and j == v) for u, v in cartesian]
        for i, j in cartesian
    ]
    rhs = [left_rates[i][3] * right_rates[j][3] for i, j in cartesian]
    return RationalSystem(matrix).solve(rhs)[0]


# Coefficients use highest power first, as in the accompanying note.
TRIPLE_D = (1152, 34848, 454800, 3369232, 15729816, 48589634, 101282891,
            142237614, 131490837, 75846294, 24399630, 3280500)
TIE_P = (72, 1932, 21694, 133713, 496252, 1135941, 1561626, 1172070, 364500)
MARKOV_P = (18, 291, 1653, 4106, 3960)
MOMENT_P = (9216, 377856, 7000320, 77645472, 576163632, 3028112416, 11639721776,
            33309679994, 71523613861, 115181423031, 137897725788, 120436573761,
            74192673735, 30381707772, 7375810590, 797161500)
COVARIANCE_P = (6, 305, 5892, 53977, 237210, 464400, 303750)
POSITIVE_GAP = (432, 56208, 1352640, 15137756, 98004241, 401239084, 1078458051,
                1915802538, 2204675514, 1557575784, 602727480, 96228000)


def polyval(coefficients, value):
    total = 0
    for coefficient in coefficients:
        total = total * value + coefficient
    return total


def multiply(*polys):
    coefficients = [1]
    for polynomial in polys:
        output = [0] * (len(coefficients) + len(polynomial) - 1)
        for i, a in enumerate(coefficients):
            for j, b in enumerate(polynomial):
                output[i + j] += a * b
        coefficients = output
    return tuple(coefficients)


def formulas():
    markov_d = multiply((1, 2), (3, 25, 36), (24, 138, 55))
    joint_p = multiply((4, 14, 9), TIE_P)
    joint_moment_d = multiply((2, 13, 9), (8, 26, 9), TRIPLE_D)
    covariance_d = multiply((9,), (1, 9), (2, 5), (2, 13, 9), (2, 37, 161, 150))
    a, b = multiply(joint_p, markov_d), multiply(MARKOV_P, TRIPLE_D)
    padding = (0,) * (len(a) - len(b))
    gap = multiply((2, 0, 0), POSITIVE_GAP)
    assert tuple(x - y for x, y in zip(a, padding + b)) == (0,) * (len(a) - len(gap)) + gap
    assert min(POSITIVE_GAP) > 0
    return ((joint_p, TRIPLE_D), (MARKOV_P, markov_d),
            (multiply((2,), MOMENT_P), joint_moment_d),
            (multiply((2,), COVARIANCE_P), covariance_d))


def certify_symbolic(compute, numerator, denominator, dimension, order):
    """Cramer's rule reduces the identity to finitely many exact integer probes."""
    d = dimension * order
    # The weaker degree bound d on both actual polynomials also handles
    # a centered moment obtained by subtracting a constant.
    checks = d + max(len(numerator), len(denominator))
    for raw in range(checks):
        r = Fraction(raw)
        assert compute(r) * polyval(denominator, r) == polyval(numerator, r)
    return checks


def polynomial_product(left, right):
    output = Counter()
    for (i, j), a in left.items():
        for (u, v), b in right.items():
            output[i + u, j + v] += a * b
    return output


def polynomial_eval(polynomial, left, right):
    return sum(value * left**i * right**j for (i, j), value in polynomial.items())


def bivariate_certificate():
    raw = loads(Path(__file__).with_name("diagonal-polynomials.json").read_text())
    p, q, u, v = (Counter({(i, j): count for i, j, count in raw[key]}) for key in (
        "joint_numerator", "joint_denominator", "surrogate_numerator", "surrogate_denominator"
    ))
    cross_difference = polynomial_product(p, v)
    cross_difference.subtract(polynomial_product(u, q))
    terms = {index: coefficient for index, coefficient in cross_difference.items() if coefficient}
    assert len(terms) == 176 and min(terms.values()) == 108
    assert all(i > 0 and j > 0 for i, j in terms)
    assert all(min(poly.values()) > 0 and poly[0, 0] > 0 for poly in (q, v))

    comparisons = {}
    for label, compute, numerator, denominator, states in (
        ("joint_bivariate_diagonal", lambda a, b: first_resolution(2, (a, b))[7], p, q, 16),
        ("markov_bivariate_diagonal", spatial_markov_mass, u, v, 9),
    ):
        maximum_degree = states + max(i + j for i, j in numerator.keys() | denominator.keys())
        count = 0
        for a in range(maximum_degree + 1):
            for b in range(maximum_degree + 1 - a):
                exact = compute(Fraction(a), Fraction(b))
                assert exact * polynomial_eval(denominator, a, b) == polynomial_eval(numerator, a, b)
                count += 1
        comparisons[label] = count
    return comparisons


def replay():
    tie, markov, moment, covariance = formulas()
    assert len(graph(2, 3, first_only=True, mirror=True)) == 12
    assert len(graph(2, 3, first_only=True)) == 16
    assert len(graph(2, 3)) == 28
    assert len(graph(3, 2)) == 17
    assert len(graph(2, 2, first_only=True)) == 3
    probes = {
        "triple_diagonal": certify_symbolic(lambda r: first_resolution(2, (r, r), mirror=True)[7], *tie, 12, 1),
        "spatial_markov_diagonal": certify_symbolic(lambda r: spatial_markov_mass(r, r), *markov, 9, 1),
        "triple_height_product": certify_symbolic(lambda r: separate_heights(2, (r, r), (1, 1, 1)),
                                                  *moment, 28, 3),
        "three_sample_height_covariance": certify_symbolic(
            lambda r: separate_heights(3, (r,), (1, 1)) - Fraction(16, 9), *covariance, 17, 2),
    }
    probes.update(bivariate_certificate())

    projection_checks = 0
    for left, right in product(map(Fraction, ("0", "1/3", "1", "7/3")), repeat=2):
        rates = left, right
        ordinary = first_resolution(2, rates)
        assert sum(ordinary.values()) == 1
        reversed_probabilities = first_resolution(2, (right, left))
        assert all(ordinary[mask] == reversed_probabilities[reflect((mask,), 3)[0]] for mask in ordinary)
        if left == 0 or right == 0:
            separated = right if left == 0 else left
            assert ordinary[7] == (9 + separated) / (9 + 13 * separated + 2 * separated**2)
        for power, pair_rates in (((1, 1, 0), left), ((0, 1, 1), right), ((1, 0, 1), left + right)):
            exact_pair = separate_heights(2, (pair_rates,), (1, 1))
            assert exact_pair == 1 + (9 + pair_rates) / (9 + 13 * pair_rates + 2 * pair_rates**2)
            assert separate_heights(2, rates, power) == exact_pair
        for args in ((0, 0, 0), (1, Fraction(2, 3), 2)):
            assert laplace(2, rates, args) == laplace(2, rates, args, compact=False)
            projection_checks += 1

    examples = {}
    for i in (0, 1, 2):
        examples[str(i)] = {
            key: str(Fraction(polyval(num, i), polyval(den, i)))
            for key, (num, den) in zip(tuple(probes)[:4], (tie, markov, moment, covariance))
        }
    return {"exact_polynomial_identity_probes": probes, "full_chain_comparisons": projection_checks,
            "states": {"triple_first_unfolded": 16, "triple_first_reflected": 12,
                       "two_sample_three_locus_moments": 28, "three_sample_two_locus_moments": 17},
            "equal_rate_examples": examples}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sample", type=int, default=2)
    parser.add_argument("--rates", nargs="+", type=Fraction)
    settings = parser.add_mutually_exclusive_group()
    settings.add_argument("--powers", nargs="+", type=int)
    settings.add_argument("--laplace", nargs="+", type=Fraction)
    args = parser.parse_args()
    if args.rates is None:
        print(dumps(replay(), indent=2))
    else:
        if args.sample < 2 or any(r < 0 for r in args.rates):
            parser.error("Supply at least two samples and nonnegative rates")
        queries = args.powers if args.powers is not None else args.laplace
        if queries is not None and (len(queries) != len(args.rates) + 1 or any(q < 0 for q in queries)):
            parser.error("Supply one nonnegative query coefficient per locus")
        if args.powers is not None:
            answer = separate_heights(args.sample, tuple(args.rates), tuple(args.powers))
        elif args.laplace is not None:
            answer = laplace(args.sample, tuple(args.rates), tuple(args.laplace))
        else:
            answer = {mask: str(p) for mask, p in first_resolution(args.sample, tuple(args.rates)).items()}
        print(dumps(str(answer) if isinstance(answer, Fraction) else answer, indent=2))
