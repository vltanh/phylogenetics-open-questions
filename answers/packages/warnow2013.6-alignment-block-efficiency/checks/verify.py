"""Independently enumerate JC69 quartet patterns and exact score moments."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

STATES = tuple(range(4))
PATTERNS = tuple(product(STATES, repeat=4))


def transition(fidelity, source, destination):
    return fidelity * (source == destination) + (1 - fidelity) / 4


def site_pattern(x, cut_fidelity, plus):
    a, b, c, d = x if plus else (x[0], x[2], x[1], x[3])
    pendant = F(1, 2)

    def leaf_probability(s, x0, x1):
        return transition(pendant, s, x0) * transition(pendant, s, x1)

    return sum(leaf_probability(s, a, b) * transition(cut_fidelity, s, t)
               * leaf_probability(t, c, d) / 4 for s, t in product(STATES, repeat=2))


def contrast(x, y):
    return (int(x[0] == y[1]) + int(x[1] == y[0])
            + int(x[2] == y[3]) + int(x[3] == y[2])
            - int(x[0] == y[2]) - int(x[2] == y[0])
            - int(x[1] == y[3]) - int(x[3] == y[1]))


def check():
    star = {x: site_pattern(x, F(1), True) for x in PATTERNS}
    assert sum(star.values()) == 1
    counts = defaultdict(Counter)
    information = F(0)
    for x in PATTERNS:
        assert star[x] == site_pattern(x, F(1), False)
        derivative = site_pattern(x, F(0), True) - site_pattern(x, F(0), False)
        information += derivative ** 2 / star[x]
        if derivative:
            typ = tuple(sorted(Counter(x).values()))
            counts[typ][abs(derivative), star[x]] += 1
    assert dict(counts) == {
        (2, 2): {(F(5, 512), F(13, 4096)): 24},
        (1, 1, 2): {(F(3, 1024), F(9, 4096)): 96},
    }
    assert information == F(57, 52)

    matrix = [[0, 1, -1, 0], [1, 0, 0, -1], [-1, 0, 0, 1], [0, -1, 1, 0]]
    assert all(sum(row) == 0 for row in matrix)
    trace = sum(matrix[i][j] * matrix[j][i] for i, j in product(STATES, repeat=2))
    gaussian_info = 3 * F(1, 2) * trace * F(1, 3) ** 2
    assert gaussian_info == F(4, 3)
    assert information / gaussian_info == F(171, 208)

    def single_score(x):
        return F(8, 9) * contrast(x, x)

    assert sum(star[x] * single_score(x) ** 2 for x in PATTERNS) == F(44, 27)
    variance2 = sum(star[x] * star[y] *
                    (F(1, 2) * (single_score(x) + single_score(y)
                                 + F(16, 9) * contrast(x, y))) ** 2
                    for x, y in product(PATTERNS, repeat=2))
    # Expand each count dot product into the two paired sites and the two mixed sites.
    assert variance2 == F(4, 3) + F(8, 54)

    for q in (F(0), F(1, 3), F(1, 2), F(7, 9), F(1)):
        for plus in (False, True):
            expected = sum(site_pattern(x, q, plus) * single_score(x) for x in PATTERNS)
            assert expected == (1 if plus else -1) * F(2, 3) * (1 - q)


def check_decision_laws():
    """Aggregate labelled block counts before comparing the likelihood and score rules."""
    from decimal import Decimal, localcontext

    star = [site_pattern(x, F(1), True) for x in PATTERNS]
    plus = [site_pattern(x, F(0), True) for x in PATTERNS]
    minus = [site_pattern(x, F(0), False) for x in PATTERNS]
    # Each marginal has a separate integer coordinate for each nucleotide.
    unit = [tuple(int(x[i] == a) for i in STATES for a in STATES) for x in PATTERNS]
    for length in (1, 2):
        grouped = defaultdict(lambda: [F(0)] * 4)
        for sites in product(range(len(PATTERNS)), repeat=length):
            key = tuple(map(sum, zip(*(unit[i] for i in sites))))
            masses = grouped[key]
            a = b = r = F(1)
            deriv = F(0)
            for i in sites:
                deriv = deriv * star[i] + r * (plus[i] - minus[i])
                r *= star[i]
                a *= (star[i] + plus[i])/2
                b *= (star[i] + minus[i])/2
            for j, value in enumerate((r, deriv, a, b)):
                masses[j] += value
        assert [sum(t) for t in zip(*grouped.values())] == [1, 0, 1, 1]
        information = slope = variance = F(0)
        # Internal fidelity 1/2 corresponds to t = log(2).
        with localcontext() as ctx:
            ctx.prec = 50
            def dec(x):
                return Decimal(x.numerator)/x.denominator

            t = Decimal(2).ln()
            L = D = regret = Decimal(0)
            for key, (r, deriv, a, b) in grouped.items():
                score = F(16, 9*length) * sum(
                    (key[i]-key[12+i])*(key[4+i]-key[8+i]) for i in STATES)
                swapped = key[:4] + key[8:12] + key[4:8] + key[12:]
                assert grouped[swapped] == [r, -deriv, b, a]
                information += deriv**2/r
                slope += deriv*score
                variance += r*score**2
                ell = dec(a/b).ln()
                L += dec(a+b)*ell**2
                D += dec(a+b)*(ell-t*dec(score))**2
                regret += dec(max(a, b)-(a if score >= 0 else b))/2
            assert 4*regret**2 <= (2+L)*D
        assert slope == F(4, 3)
        assert variance == F(4, 3) + F(8, 27*length)
        assert slope**2/variance <= information <= length*F(57, 52)
        if length == 1:
            assert information == F(57, 52)
        else:
            assert F(130109, 100000) < information < F(130110, 100000)
            assert F(84248, 100000) < F(57, 52)/information < F(84249, 100000)
            assert slope**2/variance == F(6, 5)
        print('Count information at block length', length, '=', information)


if __name__ == "__main__":
    check()
    check_decision_laws()
    print("Checked 256 quartet patterns, 65,536 two-site moments, and both information constants.")
