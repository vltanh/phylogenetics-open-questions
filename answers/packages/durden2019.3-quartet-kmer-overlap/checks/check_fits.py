"""Enclose actual competing quartet fits by exact rational interval tests.

For a fixed trial population the distance decreases strictly in the path
product. Inverting its binomial polynomial bounds the path product. A sign
change between alternative crossing products then forces a second tree.
"""

from fractions import Fraction as Q
from math import comb, lcm


def coefficients(k, population):
    theta = 3 * population / 8
    return [comb(k, j) * 3**j / (1 + 8 * j * theta / 3) for j in range(k + 1)]


def distance(k, m, population, path):
    total = sum(coef * path**j for j, coef in enumerate(coefficients(k, population)))
    return 2 * (m - k + 1) * (1 - total / 4**k)


def path_interval(k, m, population, observed, bits=90):
    # Clear all denominators for the polynomial P(x) = sum(c_j x^j) - target.
    poly = coefficients(k, population)
    poly[0] -= 4**k * (1 - observed / (2 * (m - k + 1)))
    scale = lcm(*(x.denominator for x in poly))
    coeffs = [int(x * scale) for x in poly]
    assert coeffs[0] < 0 < sum(coeffs)
    assert all(x > 0 for x in coeffs[1:])
    # Maintain P(left/den) <= 0 < P((left+1)/den).
    left, den = 0, 1
    for _ in range(bits):
        mid = 2 * left + 1
        den *= 2
        val = coeffs[-1]
        power = den
        for c in reversed(coeffs[:-1]):
            val = mid * val + c * power
            power *= den
        left = mid if val <= 0 else mid - 1
    return Q(left, den), Q(left + 1, den)


def check(k, cut):
    m = k + 23
    step = Q(1, 10**8)
    e = Q(1, 16 * k)
    defect = 9 * (k - 1) * cut * e**2 * step / (1 + 2 * cut) ** 2
    assert 0 < defect < Q(1, 4) and 0 < 4 * e < Q(1, 4)
    paths = [
        2 * e**2,
        3 * e**2 * (1 - defect),
        4 * e**2 * (1 - defect),
        6 * e**2 * (1 - defect),
        8 * e**2 * (1 - defect),
        12 * e**2,
    ]
    data = [distance(k, m, cut - step, x) for x in paths]

    def test(population):
        intervals = [path_interval(k, m, population, d) for d in data]
        low, high = zip(*intervals, strict=True)
        if low[0] * low[5] > high[1] * high[4]:
            return 1, low, high
        assert high[0] * high[5] < low[1] * low[4]
        return -1, low, high

    left, right = cut, cut + 2 * step
    assert test(left)[0] > 0 > test(right)[0]
    for _ in range(21):
        mid = (left + right) / 2
        if test(mid)[0] > 0:
            left = mid
        else:
            right = mid
    assert cut < left < right < cut + 3 * step
    # The recovered path products increase in the population coordinate.
    sign_l, low, _ = test(left)
    sign_r, _, high = test(right)
    assert sign_l > 0 > sign_r
    assert all(0 < l < h < 1 for l, h in zip(low, high, strict=True))
    # At a crossing, x12*x34=x13*x24. The internal fidelity squared
    # is (x12*x34)/(x14*x23), and the pendant fidelities squared
    # follow from the within-cherry products and cross-pair ratios.
    assert high[0] * high[5] < low[2] * low[3]
    assert low[0] * low[5] > Q(3, 4) ** 2 * high[2] * high[3]
    for i, j, n in [(2, 0, 4), (2, 4, 0), (3, 0, 1), (3, 1, 0)]:
        assert high[i] * high[j] < Q(1, 4) ** 2 * low[n]
    return left, right


if __name__ == "__main__":
    for length in (2, 3, 5, 9):
        for center in (Q(1, 4), Q(1), Q(5)):
            lower, upper = check(length, center)
            print(
                f"k={length}, cut={center}, competing population in ({lower}, {upper})"
            )
