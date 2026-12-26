#!/usr/bin/env python3
"""Literal Kingman history replay reused with credit from castles.5-balanced-moment-fibres.
Independent of this package's estimator and bias formulas.

The first check does not use the CASTLES moment formulas. It constructs the
two cherry populations, enumerates Kingman merger histories above the root,
suppresses the degree-two root by identifying complementary edge splits,
and averages the resulting five unrooted edge lengths by topology.
"""
from __future__ import annotations

import itertools
import json
from pathlib import Path

import sympy as S

ROOT = Path(__file__).resolve().parents[1]
TAXA = frozenset(range(4))
R = S.Rational
x, y, t, u, a, b, c, la, lb, lc, ld = S.symbols(
    "x y t u a b c la lb lc ld", positive=True
)


def root_histories(active, edges, probability):
    """Every root-population history with exact conditional mean edge lengths."""
    if len(active) == 1:
        yield probability, edges
        return
    k = len(active)
    rate = k * (k - 1) // 2
    advanced = {cluster: length + c / rate for cluster, length in active.items()}
    for left, right in itertools.combinations(tuple(active), 2):
        nxt = {cl: le for cl, le in advanced.items() if cl not in (left, right)}
        nxt[left | right] = S.Integer(0)
        finished = dict(edges)
        finished[left], finished[right] = advanced[left], advanced[right]
        yield from root_histories(nxt, finished, probability / rate)


def cherry(i, j, duration, survival, rate, li, lj, success):
    if success:
        # E[W | W < duration], W exponential of rate one.
        wait = (1 - (duration + 1) * survival) / (1 - survival)
        edges = {frozenset([i]): li + rate * wait,
                 frozenset([j]): lj + rate * wait}
        active = {frozenset([i, j]): rate * (duration - wait)}
        return 1 - survival, active, edges
    return survival, {frozenset([i]): li + rate * duration,
                      frozenset([j]): lj + rate * duration}, {}


def literal_means():
    mass = [S.Integer(0), S.Integer(0)]  # nonmatching, matching
    totals = [[S.Integer(0) for _ in range(5)] for _ in range(2)]
    count = 0
    for left_ok, right_ok in itertools.product((False, True), repeat=2):
        pl, al, el = cherry(0, 1, t, x, a, la, lb, left_ok)
        pr, ar, er = cherry(2, 3, u, y, b, lc, ld, right_ok)
        for prob, edges in root_histories(al | ar, el | er, pl * pr):
            count += 1
            # Suppressing the root merges its two complementary edge splits.
            lengths = [S.Integer(0) for _ in range(5)]
            internal_split = None
            for cluster, length in edges.items():
                complement = TAXA - cluster
                if len(cluster) == 1:
                    lengths[next(iter(cluster))] += length
                elif len(complement) == 1:
                    lengths[next(iter(complement))] += length
                else:
                    assert len(cluster) == len(complement) == 2
                    key = min(tuple(sorted(cluster)), tuple(sorted(complement)))
                    assert internal_split in (None, key)
                    internal_split = key
                    lengths[4] += length
            matching = int(internal_split == (0, 1))
            mass[matching] += prob
            for i in range(5):
                totals[matching][i] += prob * lengths[i]
    mass = [S.factor(v) for v in mass]
    assert S.simplify(mass[0] - 2 * x * y / 3) == 0
    assert S.simplify(mass[1] - (1 - 2 * x * y / 3)) == 0
    means = [[S.factor(v / mass[j]) for v in totals[j]] for j in range(2)]
    return count, means


def model(xx=x, yy=y, tt=t, uu=u, aa=a, bb=b, cc=c,
          leaves=(la, lb, lc, ld)):
    q = xx * yy
    d = 3 - 2 * q
    hx, hy = tt + xx - 1, uu + yy - 1
    na, nb = (leaves[i] + tt * aa + 2 * cc / 3 for i in (0, 1))
    nc, nd = (leaves[i] + uu * bb + 2 * cc / 3 for i in (2, 3))
    da = (-3 * aa * hx + cc * (3 * xx - q - 2)) / d
    dc = (-3 * bb * hy + cc * (3 * yy - q - 2)) / d
    di = (3 * aa * hx + 3 * bb * hy + 3 * cc * (q - xx - yy + 1)) / d
    return [na, nb, nc, nd, cc], [na + da, nb + da, nc + dc, nd + dc, cc + di]



def verify_moments():
    histories, observed = literal_means()
    expected = model()
    for v, w in zip(sum(observed, []), sum(expected, [])):
        assert S.factor(v - w) == 0
    return {"rooted_merger_histories": histories, "symbolic_conditional_means": 10}
