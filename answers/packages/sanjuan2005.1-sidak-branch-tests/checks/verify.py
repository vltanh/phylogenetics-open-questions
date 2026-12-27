"""Rational design algebra and an interval certificate for the 5% example."""
from fractions import Fraction as Q
from itertools import combinations

from mpmath import iv


def solve(matrix, rhs):
    """Gaussian elimination over the rationals for an invertible square system."""
    rows = [row[:] + [entry] for row, entry in zip(matrix, rhs)]
    for column in range(len(rows)):
        pivot = next(i for i in range(column, len(rows)) if rows[i][column])
        rows[pivot], rows[column] = rows[column], rows[pivot]
        divisor = rows[column][column]
        rows[column] = [value / divisor for value in rows[column]]
        for row, entries in enumerate(rows):
            if row != column:
                factor = entries[column]
                rows[row] = [
                    left - factor * right for left, right in zip(entries, rows[column])
                ]
    return [row[-1] for row in rows]


def gram(weight):
    pairs = list(combinations(range(5), 2))
    pendant = [[Q(tip in pair) for pair in pairs] for tip in range(5)]
    internal = [
        [Q((a in cherry) != (b in cherry)) for a, b in pairs]
        for cherry in ({0, 1}, {3, 4})
    ]
    weights = [weight if 2 in pair else Q(1) for pair in pairs]

    def dot(left, right):
        return sum(w * a * b for w, a, b in zip(weights, left, right))

    nuisance = [[dot(left, right) for right in pendant] for left in pendant]
    cross = [[dot(left, right) for right in pendant] for left in internal]
    corrections = [solve(nuisance, column) for column in cross]
    return [
        [
            dot(left, right) - sum(a * b for a, b in zip(cross[i], corrections[j]))
            for j, right in enumerate(internal)
        ]
        for i, left in enumerate(internal)
    ]


def check_gram():
    samples = [Q(i, j) for i in range(1, 20) for j in range(1, 7)]
    samples.append(Q(81, 16))
    for t in samples:
        scale = Q(2, 3) / (t + 2)
        diagonal, off_diagonal = scale * (5 * t + 4), scale * (4 - t)
        assert gram(t) == [[diagonal, off_diagonal], [off_diagonal, diagonal]]
    base, obtuse = gram(Q(1)), gram(Q(81, 16))
    assert base[0][1] / base[0][0] == Q(1, 3)
    assert obtuse[0][1] < 0
    print(f"{len(samples)} exact Schur complement checks")


def check_five_percent():
    iv.dps = 35
    zero, one = iv.mpf(0), iv.mpf(1)
    low, high = iv.mpf("-1.572"), iv.mpf("2.802")
    cosine, sine = one / 3, 2 * iv.sqrt(2) / 3
    cutoff = iv.mpf(81) / 25
    n = 8192
    width = (high - low) / n
    assert low < -iv.pi / 2
    assert iv.cos(iv.mpf("1.231")) < cosine
    assert iv.pi / 2 + iv.mpf("1.231") < high
    assert high < iv.pi
    assert 16 / (iv.exp(2) * cutoff) < iv.mpf("0.7")

    def maximum(x, y):
        return iv.mpf([max(x.a, y.a), max(x.b, y.b)])

    def tail(gap):
        gap = maximum(zero, gap)
        if gap.b == 0:
            return zero
        lower = iv.exp(-cutoff / (2 * gap.a)).a if gap.a > 0 else zero
        upper = iv.exp(-cutoff / (2 * gap.b)).b
        return iv.mpf([lower, upper])

    marginal, family = zero, zero
    for j in range(n):
        phi = low + (j + one / 2) * width
        cos_phi, sin_phi = iv.cos(phi), iv.sin(phi)
        against_first = maximum(zero, cos_phi) ** 2
        against_second = maximum(zero, cosine * cos_phi + sine * sin_phi) ** 2
        ray_maximum = maximum(against_first, against_second)
        sin_difference = sine * cos_phi - cosine * sin_phi
        if phi.a >= 0 and sin_difference.a >= 0:
            projected = one
        elif phi.b < 0 or sin_difference.b < 0:
            projected = ray_maximum
        else:
            projected = iv.mpf([ray_maximum.a, one])
        single_gap = projected - against_second
        other_gap = projected - against_first
        marginal += tail(single_gap)
        family += tail(maximum(single_gap, other_gap))

    # Sum the uniform midpoint Lipschitz error over the integration interval.
    error = iv.mpf("0.7") * (high - low) ** 2 / (8 * iv.pi * n)
    remainder = iv.mpf([-error.b, error.b])
    marginal = marginal * width / (2 * iv.pi) + remainder
    family = family * width / (2 * iv.pi) + remainder
    assert marginal.b < iv.mpf("0.02530")
    assert family.a > iv.mpf("0.05024")
    assert one - iv.sqrt(iv.mpf("0.95")) > iv.mpf("0.02530")
    print("Exact marginal tail enclosure:", marginal)
    print("Joint maximum tail enclosure:", family)


if __name__ == "__main__":
    check_gram()
    check_five_percent()
