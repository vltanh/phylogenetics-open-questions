"""Exact paired-root likelihood test and finite-sample risk.

All arithmetic is rational when X, Y, r are rational. Indices are ADR Table 5,
numbered 1,...,15. This is a two-candidate experiment, not a general tree search.
"""

from collections import defaultdict
from fractions import Fraction as F


SWAP = (1, 3, 2, 4, 6, 5, 10, 11, 12, 7, 8, 9, 13, 15, 14)
CHERRIES = (
    ((0, 1), (3, 4)), ((0, 1), (2, 4)), ((0, 1), (2, 3)),
    ((0, 2), (3, 4)), ((0, 2), (1, 4)), ((0, 2), (1, 3)),
    ((0, 3), (2, 4)), ((0, 3), (1, 4)), ((0, 3), (1, 2)),
    ((0, 4), (2, 3)), ((0, 4), (1, 3)), ((0, 4), (1, 2)),
    ((1, 2), (3, 4)), ((1, 3), (2, 4)), ((1, 4), (2, 3)),
)


def law(X, Y, r):
    """Published MSC table, reparameterized by r = 1-Z**6."""
    X, Y, r = map(F, (X, Y, r))
    if not all(0 < x <= 1 for x in (X, Y, r)):
        raise ValueError("X, Y and r must lie in (0,1].")
    small = X * Y**3 * (6-r) / 90
    common = X/3 - X*Y/3 + small
    major = 1 - 2*X/3 - 2*Y/3 + X*Y/3 + small
    c = X*Y/6 - X*Y**3*(9+r)/90
    a = c + Y*(1-X)/3
    gap = X*Y**3*r/18
    p = (major, a, a+gap, common, c, c+gap, small, small,
         c+gap, small, small, c, common, small, small)
    q = tuple(p[i-1] for i in SWAP)
    return p, q


def sufficient_counts(indices):
    """Two signed counts contain the complete paired-root likelihood ratio."""
    da = dc = 0
    for i in indices:
        if not 1 <= i <= 15:
            raise ValueError("Gene topology indices must be 1,...,15.")
        if i == 3:
            da += 1
        elif i == 2:
            da -= 1
        elif i in (6, 9):
            dc += 1
        elif i in (5, 12):
            dc -= 1
    return da, dc


def choose_left_probability(X, Y, r, indices):
    """Return 0, 1/2, or 1; only ties require a fair random decision."""
    p, _ = law(X, Y, r)
    da, dc = sufficient_counts(indices)
    ratio = (p[2]/p[1])**da * (p[5]/p[4])**dc
    return F(1) if ratio > 1 else F(0) if ratio < 1 else F(1, 2)


def choose_left_sign_probability(indices):
    """Parameter-free test: sign of N6+N9-N5-N12, with a fair tie."""
    _, score = sufficient_counts(indices)
    return F(1) if score > 0 else F(0) if score < 0 else F(1, 2)


def sign_risk(X, Y, r, m):
    """Exact risk of the parameter-free test via a one-dimensional count DP.

    Parameters are needed to evaluate its risk, never to apply the test.
    O(m^2) rational operations and O(m) stored rational numbers.
    """
    if m < 0:
        raise ValueError("Sample size must be nonnegative.")
    p, _ = law(X, Y, r)
    plus, minus = p[5] + p[8], p[4] + p[11]
    steps = ((1, plus), (-1, minus), (0, 1 - plus - minus))
    masses = {0: F(1)}
    for _ in range(m):
        nxt = defaultdict(F)
        for score, mass in masses.items():
            for step, prob in steps:
                nxt[score + step] += mass * prob
        masses = nxt
    return sum((mass if score < 0 else mass / 2 if score == 0 else F(0)
                for score, mass in masses.items()), F(0))


def exact_risk(X, Y, r, m):
    """Exact minimax risk by a two-dimensional count DP.

    O(m^3) rational operations and O(m^2) stored rational numbers. Their bit
    lengths grow with m and the input bit lengths; no unit-cost bit claim.
    """
    if m < 0:
        raise ValueError("Sample size must be nonnegative.")
    p, _ = law(X, Y, r)
    a, b, c, d = p[1], p[2], p[4], p[5]
    neutral = 1-a-b-2*c-2*d
    steps = ((1, 0, b), (-1, 0, a), (0, 1, 2*d), (0, -1, 2*c), (0, 0, neutral))
    masses = {(0, 0): F(1)}
    for _ in range(m):
        nxt = defaultdict(F)
        for (da, dc), mass in masses.items():
            for ia, ic, prob in steps:
                nxt[da+ia, dc+ic] += mass*prob
        masses = nxt
    risk = F(0)
    for (da, dc), mass in masses.items():
        ratio = (b/a)**da * (d/c)**dc
        if ratio < 1:
            risk += mass
        elif ratio == 1:
            risk += mass/2
    return risk


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--X", default="1/2")
    parser.add_argument("--Y", default="1/2")
    parser.add_argument("--r", default="63/64")
    parser.add_argument("--genes", type=int, default=10)
    parser.add_argument("--indices", type=int, nargs="*",
                        help="classify ADR gene-topology indices without using X,Y,r")
    parser.add_argument("--sign-risk", action="store_true",
                        help="evaluate the signed-count risk instead of full-data minimax risk")
    args = parser.parse_args()
    if args.indices is not None:
        score = sufficient_counts(args.indices)[1]
        decision = choose_left_sign_probability(args.indices)
        print(f"signed count={score}, probability of choosing S0={decision}")
    else:
        risk = (sign_risk if args.sign_risk else exact_risk)(
            F(args.X), F(args.Y), F(args.r), args.genes)
        label = "signed-count risk" if args.sign_risk else "full-data minimax risk"
        print(f"m={args.genes}, exact {label}={risk}, decimal={float(risk):.12g}")
