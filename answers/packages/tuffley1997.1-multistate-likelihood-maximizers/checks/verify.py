#!/usr/bin/env python3
"""Independent exact checks: ancestral-state sum versus random-cluster law.

Uses only Python's standard library. Finite checks complement, not replace, Lean.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random


def components(n, edges, cut):
    parent = list(range(n))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for j, (a, b) in enumerate(edges):
        if not (cut >> j) & 1:
            parent[find(a)] = find(b)
    return [find(v) for v in range(n)]


def forest(n, edges, observed, cut, r):
    comp = components(n, edges, cut)
    colors = {}
    for v, color in observed.items():
        c = comp[v]
        if c in colors and colors[c] != color:
            return False, len(colors), Q(0)
        colors[c] = color
    return True, len(colors), Q(1, r ** len(colors))


def markov(n, edges, observed, q, r):
    """Felsenstein pruning, rooted at vertex zero, without cluster expansion."""
    adj = [[] for _ in range(n)]
    for j, (a, b) in enumerate(edges):
        adj[a].append((b, j)); adj[b].append((a, j))
    def go(v, p):
        out = [Q(int(v not in observed or observed[v] == a)) for a in range(r)]
        for w, j in adj[v]:
            if w == p:
                continue
            z = go(w, v)
            for a in range(r):
                out[a] *= sum(((1-q[j]) * int(a == b) + q[j]/r) * z[b]
                              for b in range(r))
        return out
    return sum(go(0, -1))/r


def cluster(n, edges, observed, q, r):
    ans = Q(0)
    for cut in range(1 << len(edges)):
        weight = Q(1)
        for j, p in enumerate(q):
            weight *= p if (cut >> j) & 1 else 1-p
        ans += weight * forest(n, edges, observed, cut, r)[2]
    return ans


def classify(n, edges, observed, q, r):
    k = min(forest(n, edges, observed, cut, r)[1]
            for cut in range(1 << len(edges))
            if forest(n, edges, observed, cut, r)[0])
    h = sum(1 << j for j, p in enumerate(q) if p == 1)
    u = sum(1 << j for j, p in enumerate(q) if p > 0)
    good_h, count_h, _ = forest(n, edges, observed, h, r)
    _, count_u, _ = forest(n, edges, observed, u, r)
    return good_h and count_h == k and count_u == k, Q(1, r**k)


def check(n, edges, observed, q, r):
    direct = markov(n, edges, observed, q, r)
    mixed = cluster(n, edges, observed, q, r)
    criterion, maximum = classify(n, edges, observed, q, r)
    assert direct == mixed, (n, edges, observed, q, r, direct, mixed)
    assert (direct == maximum) == criterion, (n, edges, observed, q, r)
    assert direct <= maximum


def main():
    tested = 0
    for r in (2, 3, 4):
        # Three-leaf star, all character patterns and all ternary parameters.
        for states in product(range(r), repeat=3):
            for q in product((Q(0), Q(1,2), Q(1)), repeat=3):
                check(4, [(0,1), (0,2), (0,3)], dict(zip((1,2,3), states)), q, r)
                tested += 1
    rng = Random(20261129)
    for _ in range(300):
        n = rng.randrange(2, 9)
        edges = [(v, rng.randrange(v)) for v in range(1,n)]
        degree = [0]*n
        for a,b in edges:
            degree[a] += 1; degree[b] += 1
        r = rng.randrange(2,6)
        observed = {v:rng.randrange(r) for v in range(n)
                    if degree[v] == 1 or rng.randrange(3) == 0}
        q = [rng.choice((Q(0), Q(1,3), Q(1,2), Q(2,3), Q(1))) for _ in edges]
        check(n, edges, observed, q, r)
        tested += 1
    # A continuum, not just isolated corner optima.
    for j in range(21):
        q = [Q(1), Q(1), Q(j,20)]
        assert markov(4, [(0,1),(0,2),(0,3)], {1:0,2:1,3:2}, q, 3) == Q(1,27)
    print(f'PASS: {tested} exact likelihood/classification checks; 21 continuum points.')


if __name__ == '__main__':
    main()
