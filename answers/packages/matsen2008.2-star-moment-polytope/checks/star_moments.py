#!/usr/bin/env python3
"""Exact O(n)-arithmetic star moment separation and three-support reconstruction.

The input is the averaged even Fourier pair/fourth coordinates x,y. The model
is the CLOSED CFN star-mixture polytope (endpoint fidelities are included).
This program checks its exact two-coordinate projection, not membership of
an arbitrary complete n-taxon Fourier vector when n >= 6.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Dict, Optional


def pair(k: int) -> int:
    return k * (k - 1)


def four(k: int) -> int:
    return k * (k - 1) * (k - 2) * (k - 3)


def slope(k: int) -> int:
    return (k - 2) * (k - 3)


@dataclass(frozen=True)
class Result:
    member: bool
    weights: Optional[Dict[int, Q]] = None
    # A violated inequality a*X + b*Y + c >= 0, with exact negative residual.
    separator: Optional[tuple[int, int, int]] = None
    residual: Optional[Q] = None


def separate(n: int, x: Q, y: Q) -> Result:
    if n < 4:
        raise ValueError("the two-moment characterization requires n >= 4")
    x, y = Q(x), Q(y)
    X, Y = pair(n) * x, four(n) * y
    inequalities = [(1, 0, 0), (-1, 0, pair(n)), (0, 1, 0), (slope(n), -1, 0)]
    inequalities.extend(
        (-2 * (m - 1) * (m - 2), 1, m * (m - 1) * (m - 2) * (m + 1))
        for m in range(3, n)
    )
    for a, b, c in inequalities:
        residual = a * X + b * Y + c
        if residual < 0:
            return Result(False, separator=(a, b, c), residual=residual)
    if X == 0:
        assert Y == 0
        return Result(True, weights={0: Q(1)})
    # Ratios are tested by cross multiplication; no floating-point floor.
    for m in range(3, n):
        if slope(m) * X <= Y <= slope(m + 1) * X:
            gap = slope(m + 1) - slope(m)
            a = (slope(m + 1) * X - Y) / (pair(m) * gap)
            b = (Y - slope(m) * X) / (pair(m + 1) * gap)
            weights = {0: 1 - a - b, m: a, m + 1: b}
            weights = {k: w for k, w in weights.items() if w != 0}
            assert all(w > 0 for w in weights.values())
            assert sum(weights.values()) == 1
            assert sum(w * pair(k) for k, w in weights.items()) == X
            assert sum(w * four(k) for k, w in weights.items()) == Y
            return Result(True, weights=weights)
    raise AssertionError("the slope intervals must cover the upper/lower wedge")


def hidden_parameter(n: int) -> Q:
    if n < 6:
        raise ValueError("uniform family starts at n=6")
    return Q(6, (n - 1) * (n - 2))


def mass(n: int, x: Q, mask: int) -> Q:
    """Actual sign-pattern probability from inverse Walsh transform."""
    spin = n - 2 * mask.bit_count()
    return (1 - Q(n, 2) * x + x * spin * spin / 2) / (1 << n)


def moment(n: int, x: Q, subset: int) -> Q:
    return sum(
        (mass(n, x, mask) * (-1) ** (mask & subset).bit_count()
         for mask in range(1 << n)), Q(0)
    )


def uniform_triple_profile(n: int, x: Q, subset: int) -> Q:
    """Exact construction: weight n(n-1)x/6 on a uniform active triple.

    This applies for n>=3 and 0<=n(n-1)x<=6. The remaining weight is on
    the independent boundary star. Endpoint Fourier formula is 1[A subset S]
    for even A, and zero for odd A.
    """
    from itertools import combinations
    assert n >= 3 and 0 <= pair(n) * x <= 6
    size = subset.bit_count()
    if size == 0:
        return Q(1)
    if size % 2:
        return Q(0)
    triples = [sum(1 << i for i in C) for C in combinations(range(n), 3)]
    w = Q(pair(n), 6) * x
    return w * Q(sum(subset & S == subset for S in triples), len(triples))


if __name__ == "__main__":
    import argparse, json
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int)
    parser.add_argument("x", type=Q)
    parser.add_argument("y", type=Q)
    args = parser.parse_args()
    result = separate(args.n, args.x, args.y)
    print(json.dumps({
        "member": result.member,
        "weights": None if result.weights is None else {k: str(w) for k, w in result.weights.items()},
        "separator": result.separator,
        "residual": None if result.residual is None else str(result.residual),
    }, indent=2))
