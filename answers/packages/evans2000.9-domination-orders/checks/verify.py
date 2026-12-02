"""Exact arithmetic checks for the broadcast examples in paper.tex."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, prod

P = (2, 2)
Q = (1, 3)
U = (3, 1, 1, 1, 1, 1)
V = (2, 2, 2, 2)


def posterior_from_counts(degrees, theta):
    """Return the distribution of the absolute fair-prior posterior mean."""
    agree = (1 + theta) / 2
    flip = (1 - theta) / 2
    weights = defaultdict(Fraction)
    for counts in product(*(range(d + 1) for d in degrees)):
        plus, minus = Fraction(1), Fraction(1)
        for d, k in zip(degrees, counts, strict=True):
            x = agree**k * flip ** (d - k)
            y = flip**k * agree ** (d - k)
            plus *= comb(d, k) * (agree * x + flip * y)
            minus *= comb(d, k) * (flip * x + agree * y)
        if plus + minus:
            weights[abs(plus - minus) / (plus + minus)] += (plus + minus) / 2
    assert sum(weights.values()) == 1
    return dict(weights)


def posterior_from_edges(degrees):
    """Enumerate every hidden edge-flip mask independently at theta = 1/2."""
    parent = tuple(i for i, degree in enumerate(degrees) for _ in range(degree))
    edge_count = len(degrees) + len(parent)
    likelihood = defaultdict(int)
    for mask in product((0, 1), repeat=edge_count):
        split = len(degrees)
        obs = tuple(mask[i] ^ mask[split + j] for j, i in enumerate(parent))
        likelihood[obs] += 3 ** (edge_count - sum(mask))

    weights = defaultdict(Fraction)
    for obs, a in likelihood.items():
        b = likelihood[tuple(1 - x for x in obs)]
        weights[Fraction(abs(a - b), a + b)] += Fraction(a + b, 2 * 4**edge_count)
    assert sum(weights.values()) == 1
    return dict(weights)


def hinge(weights, t):
    return sum((max(Fraction(), x - t) * w for x, w in weights.items()), Fraction())


def check_all_rate_formulas():
    for denominator in range(2, 18):
        for numerator in range(1, denominator):
            theta = Fraction(numerator, denominator)
            r = theta**2
            s = 2 * r / (1 + r)
            v = 4 * r / (1 + r) ** 2
            p, q = (posterior_from_counts(tree, theta) for tree in (P, Q))
            assert hinge(p, s) - hinge(q, s) == -r**2 * (1 - r) ** 2 / (2 * (1 + r))
            assert max(q) == v
            assert max(p) - v == 4 * r**2 * (1 - r) ** 2 / ((1 + r)**2 * (1 + 2*r + 5*r*r))
            assert hinge(p, v) > hinge(q, v) == 0


def check_equal_depth_reverse():
    u, v = (posterior_from_counts(tree, Fraction(1, 2)) for tree in (U, V))
    assert u == posterior_from_edges(U)
    assert v == posterior_from_edges(V)
    expected = {
        "0": "1431/65536",
        "8/33": "12699/1441792",
        "128/497": "625455/65142784",
        "2/5": "129357/5242880",
        "8/17": "29187/4456448",
        "16/25": "31239/6553600",
        "6152/9473": "14729553/2483290112",
        "20/29": "174069/15204352",
        "272/353": "49329/46268416",
        "472/553": "250533/144965632",
        "158/185": "173097/96993280",
        "7448/8177": "339309/2143551488",
        "1160/1241": "101655/325320704",
        "12448/13177": "0",
    }
    exact = {t: hinge(u, t) - hinge(v, t) for t in {0} | u.keys() | v.keys()}
    assert exact == {Fraction(t): Fraction(gap) for t, gap in expected.items()}
    assert all(gap >= 0 for gap in exact.values())

    # A direct path-event witness, independent of Pemantle–Peres Proposition 6.
    delta = Fraction(1, 16)
    moment = lambda d: delta**2 + (1 - delta**2) * delta**d
    assert prod(moment(d) for d in U) > prod(moment(d) for d in V)


if __name__ == "__main__":
    check_all_rate_formulas()
    check_equal_depth_reverse()
    print("All exact checks passed.")
