"""Exact checks for the signed transfer and single-site corner distributions."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def five_leaf_trees():
    for mid in range(5):
        others = set(range(5)) - {mid}
        for pair in combinations(sorted(others), 2):
            other = sorted(others - set(pair))
            if pair[0] < other[0]:
                yield [(5, pair[0]), (5, pair[1]), (5, 6), (6, mid),
                       (6, 7), (7, other[0]), (7, other[1])]


def extensions(x, alphabet):
    return (x + a for a in product(alphabet, repeat=3))


def cost(edges, z):
    return sum(z[u] != z[v] for u, v in edges)


def score(edges, x):
    return min(cost(edges, z) for z in extensions(x, set(x)))


def check_corners():
    # A convex extension sets the reset edges at a single-site corner.
    for r in (2, 3):
        cols = list(product(range(r), repeat=5))
        for tree in five_leaf_trees():
            for x in cols:
                z = min(extensions(x, range(r)), key=lambda h: cost(tree, h))
                if cost(tree, z) != len(set(x)) - 1:
                    continue
                kept = [(i, j) for i, j in tree if z[i] == z[j]]
                for y in cols:
                    count = sum(all(g[i] == g[j] for i, j in kept)
                                for g in extensions(y, range(r)))
                    assert count == int(all(x[i] != x[j] or y[i] == y[j]
                                            for i, j in combinations(range(5), 2)))


ANCHOR = (1, 1, 0, 0, 0)
SPECIAL = [(a, 1-a, c, d, e) for a, c, d, e in product(range(2), repeat=4)]


def products(x):
    a, _, c, d, e = (1-2*i for i in x)
    return a*c, d*e, a*d, c*e, a*c if c == d == e else 0


def cross(x, y):
    ac, de, ad, ce, _ = products(x)
    f, g, h, i, _ = products(y)
    return ac*g + de*f - ad*i - ce*h


def check_ties():
    trees = list(five_leaf_trees())
    assert len(trees) == 15
    scores = [{x: score(t, x) for x in [ANCHOR] + SPECIAL} for t in trees]
    targets = [s for s in scores if s[ANCHOR] == 1]
    assert len(targets) == 3
    for x, y, z in product(SPECIAL, repeat=3):
        change = cross(x, y)*products(z)[4]
        if change:
            assert abs(change) == 4
            values = [s[x] + s[y] + s[z] + s[ANCHOR] for s in scores]
            assert all(min(values) == s[x] + s[y] + s[z] + s[ANCHOR]
                       for s in targets)


def kernel(i, j, p, r):
    return 1-(r-1)*p if i == j else p


def law(r, rates, flip, extra):
    c, d = (3, 2) if flip else (2, 3)
    edges = [(5, 0), (5, 1), (5, 6), (6, c), (6, 7), (7, d), (7, 4)]
    if extra:
        edges += [(4, 8), (4, 9)]
    masses = {}
    for x in SPECIAL + [ANCHOR]:
        mass = 0
        for a in product(range(r), repeat=3+int(extra)):
            z = x[:4] + ((a[3],) if extra else (x[4],)) + a[:3] + x[4:]*2
            mass += prod(kernel(z[i], z[j], p, r)
                         for (i, j), p in zip(edges, rates, strict=True))/r
        masses[x] = mass
    return masses


def predicted(r, rates):
    pa, pb, ph, pc, pt, pd, pe = rates[:7]
    t, rho = 1-r*pt, 1-(r-2)*pt
    b = Q(2, r)
    off = pa+pb-2*r*pa*pb
    h0 = 2*(pa*pb + ph*off)
    h = h0 + (1-r*ph)*off
    u = (1-r*ph)*(pb-pa)
    c, d = 1-(r-2)*pc, 1-(r-2)*pd
    v, w = 1-r*pc, 1-r*pd
    if len(rates) > 7:
        p, q = rates[7:]
        same = (1-(r-1)*p)*(1-(r-1)*q)
        other = p*q
    else:
        same, other = Q(1), Q(0)
    z = (1-r*pe)*(same-other)
    e0 = 2*(other+pe*(same-other))
    e = e0+z
    left = rho*h*c + (1-rho)*h0*2*pc
    right = rho*d*e + (1-rho)*2*pd*e0
    gap = left*right - t*t*h*c*d*e
    multiplier = (v*right + t*w*c*e + t*z*c*d + rho*v*w*z)/4
    assert gap > 0 and multiplier > 0
    return (b*u*v*right, b*w*z*left, b*t*u*w*c*e, b*t*v*z*h*d, b*u*multiplier)


def check_laws():
    for r, flip, extra, pair in product((2, 3, 4, 5), (False, True), (False, True),
                                         ((1, 19), (12, 3), (6, 6))):
        rates = [Q(i, 20*r) for i in pair+(2, 3, 11, 4, 5)+((2, 13) if extra else ())]
        m = law(r, rates, flip, extra)
        assert m[ANCHOR] > 0
        moments = [sum(m[x]*products(x)[i] for x in SPECIAL) for i in range(5)]
        a, b, c, d, s = predicted(r, rates)
        assert moments == ([c, d, a, b, s] if flip else [a, b, c, d, s])
        signed = sum(m[x]*m[y]*cross(x, y) for x, y in product(SPECIAL, repeat=2))
        change = signed*s*m[ANCHOR]
        if flip:
            change = -change
        assert change == 2*(a*b-c*d)*s*m[ANCHOR]
        assert change >= 0 and (change == 0) == (pair[0] == pair[1])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    check_ties()
    check_corners()
    check_laws()
    print("Single-site corners, tie support and exact signed gains passed.")
