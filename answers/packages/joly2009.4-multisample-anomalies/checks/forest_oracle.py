"""Independent labeled-gene-tree enumeration for small sampling counts.

Adapted from the PR35 MDC forest checker; the closed count/moment formulas in
anomaly.py are deliberately not used here. Only Python's standard library.
"""
from fractions import Fraction as F
from functools import cache
from collections import defaultdict
from itertools import combinations


def node(a, b):
    return tuple(sorted((a, b), key=repr))


def forest(f):
    return tuple(sorted(f, key=repr))


@cache
def labels(t):
    return frozenset([t]) if isinstance(t, int) else labels(t[0]) | labels(t[1])


def pieces(t, cluster):
    if labels(t) <= cluster:
        return 1
    if isinstance(t, int):
        return 0
    return pieces(t[0], cluster) + pieces(t[1], cluster)


@cache
def levels(f):
    out = [{f: 1}]
    while len(next(iter(out[-1]))) > 1:
        nxt = defaultdict(int)
        for old, multiplicity in out[-1].items():
            for i, j in combinations(range(len(old)), 2):
                new = forest([old[z] for z in range(len(old)) if z not in (i, j)]
                             + [node(old[i], old[j])])
                nxt[new] += multiplicity
        out.append(dict(nxt))
    return out


def one_sequence(k, r, x):
    rates = [j * (j-1) // 2 for j in range(k, k-r-1, -1)]
    ans = F(0)
    for a in rates:
        den = 1
        for b in rates:
            if b != a:
                den *= b-a
        ans += F(x) ** a / den
    return ans


def evolve(distribution, x):
    ans = defaultdict(F)
    for f, p in distribution.items():
        for r, lev in enumerate(levels(f)):
            factor = p * one_sequence(len(f), r, x)
            for z, multiplicity in lev.items():
                ans[z] += factor * multiplicity
    return dict(ans)


def gene_law(m, a, x):
    d = evolve({tuple(range(m)): F(1)}, a)
    d = {forest(f + (m,)): p for f, p in d.items()}
    d = evolve(d, x)
    d = {forest(f + (m+1,)): p for f, p in d.items()}
    d = evolve(d, 0)
    return {f[0]: p for f, p in d.items() if len(f) == 1}


def direct_scores(m, a, x):
    law = gene_law(m, a, x)
    groups = [frozenset(range(m+1)), frozenset((m, m+1)),
              frozenset(range(m)) | {m+1}]
    ans = tuple(sum((p * (pieces(t, group)-1) for t, p in law.items()), F(0))
                for group in groups)
    return ans, law
