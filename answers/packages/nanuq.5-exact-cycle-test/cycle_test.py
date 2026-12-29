"""Finite-sample likelihood-ratio tests for the truncated equality segments."""

from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from functools import cache
from heapq import heappop, heappush
from itertools import count, permutations
from math import comb, lcm

from certificate import SignCertificate, exact_sign


def rational_text(x):
    """Represent an exact bound even when its numerator has many decimal digits."""
    if x.denominator == 1:
        return str(Decimal(x.numerator))
    return f"{Decimal(x.numerator)}/{Decimal(x.denominator)}"


def first_true(lo, hi, test):
    """First index passing a monotone predicate, or hi + 1."""
    stop = hi + 1
    while lo < stop:
        mid = (lo + stop) // 2
        if test(mid):
            stop = mid
        else:
            lo = mid + 1
    return lo


@cache
def fair_prefix(n):
    """Prefix sums of binomial weights in one row."""
    sums = [0]
    previous = 1
    for j in range(n + 1):
        sums.append(sums[-1] + previous)
        previous = previous * (n - j) // (j + 1)
    return tuple(sums)


def greater(a, b):
    return a[0] * b[1] > b[0] * a[1]


@dataclass(frozen=True)
class Calibration:
    lower: Fraction
    upper: Fraction
    splits: int
    proof: SignCertificate | None = None

    def decision(self, alpha):
        if self.upper <= alpha:
            return "reject"
        if self.lower > alpha:
            return "retain"
        return "undecided"


class FixedSize:
    """Reuse count powers and exact fair-binomial sums across quartets."""

    def __init__(self, n, floor=Fraction(1, 6)):
        if type(n) is not int or n < 1:
            raise ValueError("Give a positive integer total")
        self.n = n
        self.floor = Fraction(floor)
        if not 0 <= self.floor < 1:
            raise ValueError("Expected a floor from zero up to one")
        denominator = 2 * self.floor.denominator
        self.sat = tuple((denominator * i)**i for i in range(n + 1))
        numerators = []
        for i in range(n + 1):
            x = max(self.floor, Fraction(i, n))
            # x and (1-x)/2 both have denominators dividing denominator*n.
            a = int(denominator * n * x)
            b = int(denominator * n * (1 - x) / 2)
            numerators.append(a**i * b**(n - i))
        self.null = tuple(numerators)

    def validate(self, observed):
        if len(observed) != 3 or any(type(i) is not int or i < 0 for i in observed):
            raise ValueError("Expected three nonnegative integer counts")
        if sum(observed) != self.n:
            raise ValueError("Counts must sum to the calibration total")

    def least_favorable(self, observed, errors):
        """Maximize the ratio among rows at most errors substitutions away."""
        self.validate(observed)
        if type(errors) is not int or errors < 0:
            raise ValueError("Expected a nonnegative integer substitution budget")
        winner = tuple(observed)
        if not errors:
            return winner
        top = self.fraction(winner)
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            for m in range(max(0, observed[i] - errors), min(self.n, observed[i] + errors) + 1):
                s = self.n - m
                lo = max(0, observed[j] - errors, s - observed[k] - errors)
                hi = min(s, observed[j] + errors, s - observed[k] + errors)
                if lo > hi:
                    continue
                b = max(lo, min(hi, s // 2))
                counts = [0, 0, 0]
                counts[i], counts[j], counts[k] = m, b, s - b
                score = self.fraction(counts)
                if greater(score, top):
                    winner, top = tuple(counts), score
        return winner

    def fraction(self, counts, axis=None):
        i, j, k = counts
        numerator = max(self.null[i], self.null[j], self.null[k]) if axis is None else self.null[counts[axis]]
        return numerator, self.sat[i] * self.sat[j] * self.sat[k]

    def above_threshold(self, m, axis, observed):
        """Inclusive integer interval of count pairs with branch ratio > observed."""
        span = self.n - m

        def ratio(j):
            return self.fraction((m, j, span - j), axis)

        maximum = first_true(0, span - 1, lambda j: not greater(ratio(j + 1), ratio(j)))
        if not greater(ratio(maximum), observed):
            return None
        first = first_true(0, maximum, lambda j: greater(ratio(j), observed))
        last = first_true(maximum + 1, span, lambda j: not greater(ratio(j), observed)) - 1
        return first, last

    def coefficients(self, observed):
        """Exact coefficients of the tail on a single branch, by symmetry."""
        self.validate(observed)
        threshold = self.fraction(observed)
        values = []
        for m in range(self.n + 1):
            intervals = [self.above_threshold(m, axis, threshold) for axis in range(3)]
            intervals = sorted(interval for interval in intervals if interval is not None)
            prefix = fair_prefix(self.n - m)
            end = -1
            accepted = 0
            for lo, hi in intervals:
                lo = max(lo, end + 1)
                if lo <= hi:
                    accepted += prefix[hi + 1] - prefix[lo]
                    end = hi
            total = prefix[-1]
            values.append(Fraction(total - accepted, total))
        return tuple(values)

    def calibrate(self, observed, tolerance=Fraction(1, 100000), budget=10000, alpha=None,
                  *, exact=False, errors=0):
        """Bracket p and optionally settle the chosen level by a sign certificate."""
        controls = self.coefficients(self.least_favorable(observed, errors))
        if exact and alpha is None:
            raise ValueError("an exact decision needs a level")
        alpha = None if alpha is None else Fraction(alpha)
        result = supremum(controls, self.floor, tolerance, budget, alpha)
        if not exact or result.decision(alpha) != "undecided":
            return result
        proof = exact_sign(controls, self.floor, alpha)
        if proof.check(controls, self.floor, alpha) == "reject":
            return Calibration(result.lower, alpha, result.splits, proof)
        lower = evaluate(controls, proof.witness)
        if not alpha < lower <= result.upper:
            raise ArithmeticError("witness conflicts with the tail bracket")
        return Calibration(lower, result.upper, result.splits, proof)


def evaluate(controls, x):
    n = len(controls) - 1
    return sum(b * comb(n, j) * x**j * (1 - x)**(n - j) for j, b in enumerate(controls))


def subdivide(controls, x):
    """De Casteljau subdivision with one common denominator per layer."""
    x = Fraction(x)
    items = tuple(map(Fraction, controls))
    if not items or not 0 <= x <= 1:
        raise ValueError("supply controls and a cut in [0,1]")
    den = lcm(*(v.denominator for v in items))
    row = [v.numerator * (den // v.denominator) for v in items]
    first, last = [items[0]], [items[-1]]
    v, u = x.denominator, x.numerator
    while len(row) > 1:
        row = [(v-u)*a + u*b for a, b in zip(row, row[1:])]
        den *= v
        first.append(Fraction(row[0], den))
        last.append(Fraction(row[-1], den))
    return tuple(first), tuple(reversed(last))


def supremum(controls, floor, tolerance, budget, alpha=None):
    """Certified supremum bracket. A budget may leave a wider bracket than tolerance."""
    if tolerance <= 0 or type(budget) is not int or budget < 0 or (alpha is not None and not 0 < alpha < 1):
        raise ValueError("Expected positive tolerance, nonnegative budget, and optional level in (0, 1)")
    _, restricted = subdivide(controls, floor)
    lower = max(restricted[0], restricted[-1])
    heap = []
    ids = count()

    def push(control):
        upper = max(control)
        if upper > lower:
            heappush(heap, (-upper, next(ids), control))

    push(restricted)
    splits = 0
    while heap:
        upper = max(lower, -heap[0][0])
        if upper - lower <= tolerance or splits >= budget:
            break
        if alpha is not None and (upper <= alpha or lower > alpha):
            break
        _, _, active = heappop(heap)
        left, right = subdivide(active, Fraction(1, 2))
        lower = max(lower, left[-1])
        push(left)
        push(right)
        splits += 1
    upper = max(lower, -heap[0][0]) if heap else lower
    return Calibration(lower, upper, splits)


def simplex_distance(p, floor=Fraction(1, 6)):
    return min(
        max(0, floor - a) + max(abs(b - c), floor - a)
        for a, b, c in permutations(p)
    )


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("observed", nargs=3, type=int)
    parser.add_argument("--floor", type=Fraction, default=Fraction(1, 6))
    parser.add_argument("--alpha", type=Fraction, default=Fraction(1, 20))
    parser.add_argument("--tolerance", type=Fraction, default=Fraction(1, 100000))
    parser.add_argument("--errors", type=int, default=0)
    parser.add_argument("--budget", type=int, default=10000)
    parser.add_argument('--bounded', action='store_true', help='disable exact sign fallback')
    args = parser.parse_args()
    model = FixedSize(sum(args.observed), args.floor)
    row = model.least_favorable(args.observed, args.errors)
    result = model.calibrate(row, args.tolerance, args.budget, args.alpha, exact=not args.bounded)
    if args.errors:
        print("Least favorable counts", *row)
    print(result.decision(args.alpha))
    print(f"p-value in [{float(result.lower):.10g}, {float(result.upper):.10g}] (rounded display)")
    print(f"exact rational interval [{rational_text(result.lower)}, {rational_text(result.upper)}]")
