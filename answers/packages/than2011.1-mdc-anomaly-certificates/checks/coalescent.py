"""Exact rational Kingman forest recursion."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations


def node(a, b):
    return tuple(sorted((a, b), key=repr))


def forest(x):
    return tuple(sorted(x, key=repr))


@lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    out = []
    for k in range(1, len(labels)):
        for ss in combinations(labels[1:], k - 1):
            a = (labels[0],) + ss
            b = tuple(x for x in labels if x not in a)
            for x in trees(a):
                for y in trees(b):
                    out.append(node(x, y))
    return tuple(out)


@lru_cache(None)
def labels(t):
    return frozenset([t]) if isinstance(t, int) else labels(t[0]) | labels(t[1])


@lru_cache(None)
def clades(t):
    return (
        frozenset()
        if isinstance(t, int)
        else frozenset([labels(t)]) | clades(t[0]) | clades(t[1])
    )


def cost(g, s):
    return sum(
        len(a) - 1 - sum(b <= a for b in clades(g)) for a in clades(s) if a != labels(s)
    )


@lru_cache(None)
def merge_counts(f):
    levels = [{f: 1}]
    while len(next(iter(levels[-1]))) > 1:
        ns = defaultdict(int)
        for ff, c in levels[-1].items():
            for i, j in combinations(range(len(ff)), 2):
                z = forest(
                    [ff[x] for x in range(len(ff)) if x not in (i, j)]
                    + [node(ff[i], ff[j])]
                )
                ns[z] += c
        levels.append(ns)
    return levels


@lru_cache(None)
def seq(k, r, q):
    q = F(q)
    rates = [i * (i - 1) // 2 for i in range(k, k - r - 1, -1)]
    s = 0
    for a in rates:
        d = 1
        for b in rates:
            if a != b:
                d *= b - a
        s += q**a / d
    return s


def evolve(dist, q):
    out = defaultdict(lambda: 0)
    for f, p in dist.items():
        for r, lev in enumerate(merge_counts(f)):
            factor = seq(len(f), r, q) * p
            for z, c in lev.items():
                out[z] += factor * c
    return out


def pmf(s, qs):
    def rec(t):
        if isinstance(t, int):
            return {(t,): 1}
        a, b = rec(t[0]), rec(t[1])
        joint = defaultdict(lambda: 0)
        for x, p in a.items():
            for y, q in b.items():
                joint[forest(x + y)] += p * q
        return evolve(joint, qs.get(labels(t), F(0)))

    return {f[0]: p for f, p in rec(s).items() if len(f) == 1}
