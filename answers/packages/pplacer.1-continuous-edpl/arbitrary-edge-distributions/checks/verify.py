#!/usr/bin/env python3
"""Independent exact arithmetic checks; not a substitute for Lean compilation."""
from fractions import Fraction as Q
from random import Random
from edge_spread import (summarize, tree_from_summaries, beta_polynomial, primitive,
                         value, add, scale, mul, integrate)


def vertex_distance(parent, length, u, v):
    dist = {u: Q(0)}
    z, d = u, Q(0)
    while parent[z] is not None:
        d += length[z]
        z = parent[z]
        dist[z] = d
    z, d = v, Q(0)
    while z not in dist:
        d += length[z]
        z = parent[z]
    return d+dist[z]


def point_distance(parent, length, e, x, f, y):
    if e == f:
        return abs(x-y)
    ends_e = [(parent[e], x), (e, length[e]-x)]
    ends_f = [(parent[f], y), (f, length[f]-y)]
    return min(a+b+vertex_distance(parent, length, u, v)
               for u, a in ends_e for v, b in ends_f)


def cdf_gini(length, atoms, betas):
    """A second oracle: integrate 2 F(x)(p-F(x)), not triangular pair moments."""
    p = sum((Q(m) for _, m in atoms), Q(0))+sum((Q(m) for *_, m in betas), Q(0))
    pts = {Q(0), length}
    for x, _ in atoms:
        pts.add(Q(x))
    for lo, hi, *_ in betas:
        pts.update((Q(lo), Q(hi)))
    pts = sorted(pts)
    result = Q(0)
    for x, y in zip(pts, pts[1:]):
        cdf = [sum((Q(m) for z, m in atoms if Q(z) <= x), Q(0))]
        for lo, hi, a, b, m in betas:
            lo, hi, m = Q(lo), Q(hi), Q(m)
            if hi <= x:
                cdf[0] += m
            elif lo <= x < hi:
                prim = primitive(beta_polynomial(lo, hi, a, b, m))
                prim[0] -= value(prim, lo)
                cdf = add(cdf, prim)
        result += 2*integrate(mul(cdf, add([p], scale(cdf, -1))), x, y)
    return result


def main():
    rng = Random(271828)
    cases = 0
    # This oracle explicitly computes pairwise path distances on the tree.
    for _ in range(160):
        n = rng.randrange(2, 10)
        parent = [None]+[rng.randrange(v) for v in range(1, n)]
        length = [Q(0)]+[Q(rng.randrange(1, 10), rng.randrange(1, 5)) for _ in range(1, n)]
        raw = []
        for v in range(1, n):
            for _ in range(rng.randrange(5)):
                raw.append((v, length[v]*Q(rng.randrange(6), 5), rng.randrange(1, 8)))
        if not raw:
            raw = [(1, Q(0), 1)]
        total = sum(w for _, _, w in raw)
        atoms = [(v, x, Q(w, total)) for v, x, w in raw]
        summaries = [(Q(0), Q(0), Q(0))]+[
            summarize(length[v], [(x, w) for e, x, w in atoms if e == v])
            for v in range(1, n)]
        result = tree_from_summaries(parent, length, summaries)
        oracle = sum((w*z*point_distance(parent, length, e, x, f, y)
                      for e, x, w in atoms for f, y, z in atoms), Q(0))
        assert result['distance'] == oracle
        assert result['mean_point_distance'] <= oracle <= result['upper_distance']
        assert result['exact_correction'] <= max(length)/2
        # The means alone do not fix the correction: both certificate endpoints attain it.
        low, high = [(Q(0), Q(0), Q(0))], [(Q(0), Q(0), Q(0))]
        for v in range(1, n):
            p, first, _ = summaries[v]
            mean = first/p if p else Q(0)
            low.append(summarize(length[v], [(mean, p)]))
            high.append(summarize(length[v], [(0, p-first/length[v]),
                                              (length[v], first/length[v])]))
        assert tree_from_summaries(parent, length, low)['distance'] == result['mean_point_distance']
        assert tree_from_summaries(parent, length, high)['distance'] == result['upper_distance']
        cases += 1
    # Analytic nonuniform continuous examples, including arbitrarily skewed densities.
    for a in range(1, 17):
        p, m, g = summarize(Q(3, 2), betas=[(0, Q(3, 2), a, 1, 1)])
        assert (p, m, g) == (Q(1), Q(3*a, 2*(a+1)), Q(3*a, (a+1)*(2*a+1)))
        cases += 1
    for _ in range(60):
        atoms, betas = [], []
        for _ in range(rng.randrange(1, 5)):
            atoms.append((Q(rng.randrange(9), 8), Q(rng.randrange(1, 7), 13)))
        for _ in range(rng.randrange(1, 5)):
            lo = rng.randrange(8)
            hi = rng.randrange(lo+1, 9)
            betas.append((Q(lo, 8), Q(hi, 8), rng.randrange(1, 5),
                          rng.randrange(1, 5), Q(rng.randrange(1, 7), 13)))
        p, m, g = summarize(Q(1), atoms, betas)
        assert g == cdf_gini(Q(1), atoms, betas)
        assert 0 <= g <= 2*m*(p-m)
        cases += 1
    for j in range(11):
        q = Q(j, 10)
        p, m, g = summarize(Q(1), [(0, 1-q), (1, q)])
        assert (p, m, g) == (Q(1), q, 2*q*(1-q))
        cases += 1
    assert summarize(Q(1), betas=[(0, 1, 1, 1, 1)])[2] == Q(1, 3)
    assert summarize(Q(1), betas=[(0, 1, 2, 1, 1)])[2] == Q(4, 15)
    assert summarize(Q(1), betas=[(0, 1, 2, 2, 1)])[2] == Q(9, 35)
    print(f'PASS: {cases} exact rational cases; arbitrary trees, atoms, nonuniform densities, sharp endpoints.')


if __name__ == '__main__':
    main()
