#!/usr/bin/env python3
"""Independent exact-arithmetic checks; the universal proofs are in Lean.

The pruning implementation here sums all hidden states directly. It does not
use the five-coordinate formula to evaluate the original probabilities.
"""
from fractions import Fraction as Q
from itertools import product, combinations

PAIRS = list(combinations(range(5), 2))
PATTERNS = list(product((0, 1), repeat=5))


def prob(p, z):
    a, b, c, d, e, u, v = p
    def m(q, s, t):
        return (1 + q if s == t else 1 - q) / 2
    return sum((Q(1, 2) * m(u, r, l) * m(v, r, h) * m(c, r, z[2])
                * m(a, l, z[0]) * m(b, l, z[1]) * m(d, h, z[3]) * m(e, h, z[4])
                for r, l, h in product((0, 1), repeat=3)), Q(0))


def conditional(p):
    weights = {z: prob(p, z) for z in PATTERNS if sum(z) in (2, 3)}
    total = sum(weights.values())
    return {z: value / total for z, value in weights.items()}


def coordinates(p):
    a, _, c, d, _, u, v = p
    return a*a, d*d, a*u*c, d*v*c, a*d*u*v


def amplitudes(q):
    x, y, a, b, c = q
    return ((1+x)*(1+y)-4*c-2*a*(1+y)+2*b*(1+x),
            (1-x)*(1+y-2*b), (1-x)*(1-y),
            (1-y)*(1+x-2*a), (1+x)*(1+y)-4*c+2*a*(1+y)-2*b*(1+x))


def data(q):
    f, r, w, s, g = amplitudes(q)
    return r/w, s/w, (f-g)/(2*w), (f+g)/(2*w)


def fibre(b, t):
    r, s, d, h = b
    w = (d + r*t) / s
    return ((t-1)/(t+1), (w-1)/(w+1), (t-s)/(t+1),
            (w-r)/(w+1), (t*w-h)/((t+1)*(w+1)))


def admissible(q):
    x, y, a, b, c = q
    return (0 < x < 1 and 0 < y < 1 and min(a, b, c) > 0
            and a*b < c and a*c < x*b and b*c < y*a)


def main():
    classes = (0, 1, 2, 2, 1, 2, 2, 3, 3, 4)
    checked = 0
    for a, c, d, u, v in product((Q(1, 4), Q(1, 2), Q(3, 4)), repeat=5):
        p = (a, a, c, d, d, u, v)
        q = coordinates(p)
        assert admissible(q)
        f = amplitudes(q)
        for pair, cls in zip(PAIRS, classes):
            z = tuple(int(i in pair) for i in range(5))
            assert prob(p, z) == f[cls] / 32
            assert prob(p, z) == prob(p, tuple(1-i for i in z))
        t = (1+q[0])/(1-q[0])
        assert fibre(data(q), t) == q
        for delta in (Q(-1, 10000), Q(1, 10000)):
            candidate = fibre(data(q), t+delta)
            if admissible(candidate):
                assert data(candidate) == data(q)
                assert candidate != q
        checked += 1
    first = (Q(2,5),Q(2,5),Q(1,2),Q(2,5),Q(2,5),Q(1,5),Q(1,5))
    second = (Q(1,2),Q(1,2),Q(2,5),Q(1,2),Q(1,2),Q(5,7),Q(5,7))
    assert first != second
    assert conditional(first) == conditional(second)
    assert data(coordinates(first)) == (Q(9,7),Q(9,7),Q(0),Q(275,147))
    assert prob(first,(1,0,0,1,0)) != prob(second,(1,0,0,1,0))
    print(f"PASS: {checked} interior parameter vectors, all ten minority-pair classes,")
    print("complement symmetry, inverse coordinates, rational fibre perturbations,")
    print("and equality of all 20 labelled filtered probabilities for the exact witness.")


if __name__ == "__main__":
    main()
