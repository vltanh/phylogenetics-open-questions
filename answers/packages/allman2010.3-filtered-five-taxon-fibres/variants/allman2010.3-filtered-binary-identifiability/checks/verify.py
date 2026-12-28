#!/usr/bin/env python3
"""Independent exact-arithmetic checks against the hidden-state Markov sum."""
from fractions import Fraction as F
from itertools import product, combinations

PAIRS = list(combinations(range(5), 2))


def transition(z, i, j):
    return (1 + z if i == j else 1 - z) / 2


def mass(e, pattern):
    a, c, d, u, v = e
    i, j, k, l, m = pattern
    return sum(
        transition(c, h, k) * transition(u, h, g)
        * transition(a, g, i) * transition(a, g, j)
        * transition(v, h, f) * transition(d, f, l) * transition(d, f, m)
        for h, g, f in product(range(2), repeat=3)
    ) / 2


def coords(e):
    a, c, d, u, v = e
    return a*a, d*d, a*u*c, a*u*v*d, c*v*d


def valid(q):
    x, y, a, b, c = q
    return (0 < x < 1 and 0 < y < 1 and min(a, b, c) > 0
            and a*c < b and a*b < x*c and b*c < y*a)


def weights(q):
    x, y, a, b, c = q
    l = (1+x)*(1+y)-2*a*(1+y)+2*c*(1+x)-4*b
    r = (1+x)*(1+y)+2*a*(1+y)-2*c*(1+x)-4*b
    p = (1-x)*(1+y-2*c)
    s = (1-y)*(1+x-2*a)
    d = (1-x)*(1-y)
    return [l, p, d, d, p, d, d, s, s, r]


def data(q):
    w = weights(q)
    d = w[2]
    return w[1]/d, w[7]/d, (w[0]+w[9])/(2*d), (w[0]-w[9])/(2*d)


def fiber(q, z):
    r, s, t, h = data(q)
    w = (h+r*z)/s
    return ((z-1)/(z+1), (w-1)/(w+1), (z-s)/(z+1),
            (z*w-t)/((z+1)*(w+1)), (w-r)/(w+1))


def interval(q):
    """Return the exact open interval of feasible Möbius coordinates."""
    r, s, t, h = data(q)
    # w = p*z+b. Each pair means coefficient*z+constant > 0.
    p, b = r/s, h/s
    inequalities = [
        (F(1), -F(1)), (p, b-1),
        (F(1), -s), (p, b-r),
        (r+s*p, s*b-r*s-t),
        (t+h-p, -s*t-b+r),
        ((t-h)*p-1, (t-h)*b-r*t+s),
    ]
    lows, highs = [], []
    for a, b in inequalities:
        if a > 0:
            lows.append(-b/a)
        elif a < 0:
            highs.append(-b/a)
        else:
            assert b > 0
    return max(lows), min(highs) if highs else None


def normalized(w):
    total = sum(w)
    return [x/total for x in w]


def main():
    count = 0
    for e in product([F(1,5), F(1,2), F(4,5)], repeat=5):
        q = coords(e)
        assert valid(q)
        w = weights(q)
        for pair, weight in zip(PAIRS, w):
            pattern = tuple(int(i in pair) for i in range(5))
            assert mass(e, pattern) == weight/32
            assert mass(e, tuple(1-i for i in pattern)) == weight/32
        z0 = (1+q[0])/(1-q[0])
        assert fiber(q, z0) == q
        lo, hi = interval(q)
        assert lo < z0 and (hi is None or z0 < hi)
        z = (lo+z0)/2
        q2 = fiber(q, z)
        assert valid(q2)
        assert q2 != q
        assert normalized(weights(q2)) == normalized(w)
        # Exact coordinate inverse, written with squared positive fidelities.
        x,y,a,b,c = q2
        aa,cc,dd,uu,vv = x,a*c/b,y,a*b/(x*c),b*c/(y*a)
        assert aa*uu*cc == a*a
        assert aa*uu*vv*dd == b*b
        assert cc*vv*dd == c*c
        assert all(0 < t < 1 for t in (aa,cc,dd,uu,vv))
        for ztest in (lo-F(1,100), lo, (lo+z0)/2, z0):
            if ztest > 1 and (data(q)[3]+data(q)[0]*ztest)/data(q)[1] > 1:
                assert valid(fiber(q,ztest)) == (lo<ztest and (hi is None or ztest<hi))
        count += 1
    print(f"Verified {count} exact interior models, 20 informative patterns each, "
          "and an alternative interior point on every fiber.")
    sample = coords((F(1,2),F(2,5),F(3,5),F(7,10),F(4,5)))
    print("Example coordinate point:", sample)
    print("Exact feasible interval:", interval(sample))
    print("Data ratios (r,s,t,h):", data(sample))


if __name__ == '__main__':
    main()
