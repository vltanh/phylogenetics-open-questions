"""Infer NANUQ quartet classes, confidence sets and distances from aligned sites."""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
import json
from math import isqrt
from pathlib import Path


def radius(scale, n, channels, alpha):
    """Round up the simultaneous radius by bounding exp(1) below by 8/3."""
    if not (0 < alpha <= 1 and 0 < scale <= 1 and n >= 4 and channels > 0):
        raise ValueError("Check alpha, weights and sizes.")
    target = 2 * n**2 * channels
    m, bound = 0, alpha
    while bound < target:
        m += 1
        bound *= F(8, 3)
    value = scale * F(m, 2)
    k = value.denominator * 10**6
    return F(isqrt(value.numerator * value.denominator * 10**12) + 1, k)


def frequencies(columns, alphabet):
    """Columns map tuples of states to their weights."""
    table = defaultdict(F)
    for seq, weight in columns.items():
        for a, b in permutations(range(len(seq)), 2):
            table[a, b, seq[a], seq[b]] += weight
    return {(a, b): (sum(table[a, b, i, i] for i in alphabet),) +
            tuple(table[a, b, i, j] for i, j in product(alphabet, repeat=2))
            for a, b in permutations(range(len(next(iter(columns)))), 2)}


def rules(x, y, z, r):
    def close(a, b):
        return all(abs(s - t) <= 2*r for s, t in zip(a, b))

    other = close(y, z)
    distinct = not close(x, y) and not close(x, z)
    smaller = min(y[0], z[0])
    return (distinct and smaller + 2*r < x[0],
            other or distinct and smaller < x[0],
            other or smaller <= x[0] + 2*r)


def pair_calls(n, tables, r):
    result = set(), set(), set()
    for a, b, c in permutations(range(n), 3):
        tests = rules(tables[a, b], tables[a, c], tables[b, c], r)
        for group, accept in zip(result, tests):
            if accept:
                group.add((frozenset((a, b)), c))
    return result


def score(y, u, v, a, b, c):
    return (1 + (int(y[a])-u[a])*(int(y[b])-u[b])*(1-int(y[c])-v[c])) * F(1, 2)


def marker_calls(n, columns, r, u, v):
    if not (len(u) == len(v) == n) or any(
            s < 0 or t < 0 or s+t >= 1 for s, t in zip(u, v)):
        raise ValueError("Invalid false positive or false negative rates.")
    low, high = set(), set()
    for a, b, c in permutations(range(n), 3):
        if a > b:
            continue
        mean = sum(p * score(y, u, v, a, b, c) for y, p in columns.items())
        if mean > F(1, 2) + r:
            low.add((frozenset((a, b)), c))
        if mean > F(1, 2) - r:
            high.add((frozenset((a, b)), c))
    return low, low, high


def candidates(q):
    """Represent a split by the side containing the first taxon."""
    return {frozenset((q[0], x)) for x in q[1:]}


def retained(q, calls):
    return {p for p in candidates(q)
            if any(all((side, c) in calls for c in set(q) - side)
                   for side in (p, frozenset(q) - p))}


def resolve(q, calls):
    keep = retained(q, calls)
    if len(keep) == 1:
        return "tree", next(iter(keep))
    if len(keep) == 2:
        return "cycle", next(iter(candidates(q) - keep))
    return "star", None


def region(q, low, high):
    possible = candidates(q)
    lo, hi = retained(q, low), retained(q, high)
    trees = {("tree", p) for p in hi if lo <= {p}}
    cycles = {("cycle", p) for p in possible-lo if possible-{p} <= hi}
    return trees | cycles


def distance(n, point):
    d = [[(2*n - 4 if a != b else 0) for b in range(n)] for a in range(n)]
    for q, (kind, p) in point.items():
        for x, y in combinations(q, 2):
            across = p is not None and (x in p) != (y in p)
            value = {"star": 2, "tree": 2*int(across), "cycle": 2-int(across)}[kind]
            d[x][y] += value
            d[y][x] += value
    return d


def infer(spec):
    taxa = spec["taxa"]
    n = len(taxa)
    if n < 4 or any(not isinstance(x, str) or not x for x in taxa) or len(set(taxa)) != n:
        raise ValueError("Use distinct taxon names.")
    alpha = F(spec.get("alpha", "1/20"))
    if "blocks" in spec:
        blocks = spec["blocks"]
        alphabet = spec["alphabet"]
        if not blocks or not alphabet or len(set(alphabet)) != len(alphabet) or "markers" in spec:
            raise ValueError("Use nonempty blocks and an alphabet without repeats.")
        hist = defaultdict(F)
        for block in blocks:
            if not block:
                raise ValueError("Empty alignment block.")
            for y in block:
                if len(y) != n or set(y)-set(alphabet):
                    raise ValueError("Invalid column length or symbol.")
                hist[tuple(y)] += F(1, len(blocks)*len(block))
        r = radius(F(1, len(blocks)), n, 1+len(alphabet)**2, alpha)
        low, point, high = pair_calls(n, frequencies(hist, alphabet), r)
    else:
        sites = spec["markers"]
        if not sites or any(len(y) != n or set(y)-set("01") for y in sites):
            raise ValueError("Use nonempty polarized binary sites.")
        hist = defaultdict(F)
        for y in sites:
            hist[tuple(y)] += F(1, len(sites))
        r = radius(F(1, len(sites)), n, n, alpha)
        low, point, high = marker_calls(n, hist, r,
                                        list(map(F, spec["u"])), list(map(F, spec["v"])))

    def describe(q, state):
        kind, p = state
        if p is None:
            return {"kind": kind}
        return {"kind": kind, "cherries" if kind == "tree" else "opposites":
                [[taxa[i] for i in sorted(side)] for side in (p, set(q)-p)]}

    topologies = {q: resolve(q, point) for q in combinations(range(n), 4)}
    calls = []
    for q, state in topologies.items():
        conf = sorted(region(q, low, high), key=lambda t: (t[0], sorted(t[1])))
        calls.append({"taxa": [taxa[i] for i in q], "point": describe(q, state),
                      "region": [describe(q, t) for t in conf]})
    return {"alpha": str(alpha), "radius": str(r), "taxa": taxa,
            "quartets": calls, "distance": distance(n, topologies)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    data = json.loads(parser.parse_args().input.read_text(), parse_float=F)
    print(json.dumps(infer(data), indent=2))
