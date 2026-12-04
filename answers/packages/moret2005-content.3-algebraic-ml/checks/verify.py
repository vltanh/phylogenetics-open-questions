"""Finite boundary and likelihood checks for the exact fixed-dimensional algorithm."""
from fractions import Fraction as F
from itertools import product


def score_logs_taylor(value, terms):
    """Rational log approximation and a geometric remainder bound on [1, 2]."""
    assert 1 <= value <= 2
    z = (value - 1) / (value + 1)
    approx = 2 * sum(z ** (2 * i + 1) / (2 * i + 1) for i in range(terms))
    error = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return approx, error


def tied_two_taxon_score(equal, unequal):
    p = max(F(0), F(equal - unequal, equal + unequal))
    lo = F(1, 4) * ((equal - unequal) - p * (equal + unequal))
    if 0 < p < 1:
        assert lo == 0
    elif p == 0:
        assert lo <= 0
    else:
        assert unequal == 0
    if equal + unequal <= 20:
        value = ((1+p)/4)**equal * ((1-p)/4)**unequal
        assert all(value >= ((1+x)/4)**equal * ((1-x)/4)**unequal
                   for x in (F(i, 20) for i in range(21)))
    return p


def ridge_checks():
    # Two patterns with P_1(x,y)=xy on the unit square. Interior
    # critical values are identical along xy=m/(m+k).
    for m, k in product(range(1, 12), repeat=2):
        target = F(m, m+k)
        mids = (target, (target + 1) / 2, (target + 3) / 4, F(1))
        for x in mids:
            y = target / x
            assert 0 < x <= 1 and 0 < y <= 1
            assert x*y == target
            grad_x = m*y*(1-x*y) - k*y*x*y
            grad_y = m*x*(1-x*y) - k*x*x*y
            assert grad_x == grad_y == 0
            assert (x*y)**m * (1-x*y)**k == target**m * (1-target)**k


def cfn_pruning_checks():
    # Four leaves on a star with all edges tied to the fidelity z.
    # Check the conditional pruning coefficient expression using each ancestral state.
    def trans(z, parent, child):
        return (1 + z * (1 if parent == child else -1)) / 2

    combinations = 0
    for z in (F(i, 13) for i in range(14)):
        total = 0
        for column in product(range(2), repeat=4):
            direct = sum(
                trans(z, u, a) * trans(z, u, b) * trans(z, u, c) * trans(z, u, d) / 2
                for u in range(2) for a, b, c, d in (column,))
            ones = sum(column)
            grouped = F(1, 32) * ((1+z)**ones * (1-z)**(4-ones) +
                                  (1-z)**ones * (1+z)**(4-ones))
            assert direct == grouped
            total += direct
            combinations += 1
        assert total == 1
    return combinations


if __name__ == "__main__":
    finite = [(m, k) for m, k in product(range(11), repeat=2) if m+k]
    large = 1 << 256
    for m, k in finite + [(large + 19, large), (large, 0), (0, large), (large, large + 1)]:
        tied_two_taxon_score(m, k)
    ridge_checks()
    for denominator in range(1, 15):
        z = F(denominator + 1, denominator)
        fine, fine_error = score_logs_taylor(z, 35)
        coarse, coarse_error = score_logs_taylor(z, 16)
        assert fine - coarse >= 0
        assert fine + fine_error <= coarse + coarse_error
    print(f"Verified {len(finite) + 4} tied-parameter count pairs, 484 stationary ridge points, "
          f"14 logarithm remainder bounds, and {cfn_pruning_checks()} exact CFN pruning values.")
