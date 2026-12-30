#!/usr/bin/env python3
"""Exact equal-input residual rows indexed by joint pattern counts.

Provide frequencies and two patterns for an entry, or a list of observed
patterns for a mean score over ordered distinct sites. Frequencies use
integers or rational strings. States are indexed from zero.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial, prod
import argparse
import json
from pathlib import Path


def counts(word, k):
    return tuple(word.count(i) for i in range(k))


def table(x, y, k):
    if len(x) != len(y):
        raise ValueError("patterns must have the same length")
    entries = [[0] * k for _ in range(k)]
    for a, b in zip(x, y):
        if not (type(a) is type(b) is int and 0 <= a < k and 0 <= b < k):
            raise ValueError("invalid state index")
        entries[a][b] += 1
    return tuple(map(tuple, entries))


def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for h in range(n + 1):
        for tail in compositions(n - h, k - 1):
            yield (h,) + tail


def multiplicity(row):
    return factorial(sum(row)) // prod(map(factorial, row))


@lru_cache(maxsize=8192)
def couplings(rows, cols):
    """Tables with given margins and counts of assignments to labelled items."""
    if len(rows) == 1:
        return (((cols,), multiplicity(cols)),)
    result = []
    for head in compositions(rows[0], len(cols)):
        rest = tuple(x - y for x, y in zip(cols, head))
        if min(rest) >= 0:
            for tail, count in couplings(rows[1:], rest):
                result.append(((head,) + tail, multiplicity(head) * count))
    return tuple(result)


@lru_cache(maxsize=512)
def touchard_values(n, z):
    # A new label joins an existing block or creates its own block.
    stirling = [1]
    values = [F(1)]
    for m in range(1, n + 1):
        stirling = [0] + [j * stirling[j] + stirling[j - 1] for j in range(1, m)] + [1]
        values.append(sum(a * z**j for j, a in enumerate(stirling)))
    return tuple(values)


def aggregate(v, t, moments):
    """Sum the pattern Gram kernel over the orbit t, at a pattern in v."""
    k = len(v)
    total = F(0)
    for slices in product(*(couplings(a, b) for a, b in zip(v, t))):
        term = prod(count for _, count in slices)
        for i in range(k):
            for j in range(k):
                size = sum(mat[i][j] for mat, _ in slices)
                if size:
                    term *= moments[i][j][size]
        total += term
    return total


def sweep(cols, x, weights):
    """Orthogonal rejection in the orbit-size weighted metric."""
    def dot(v, w):
        return sum(a*b*m for a, b, m in zip(v, w, weights))

    def reject(v, u, norm):
        scale = dot(v, u) / norm
        return [a - scale*b for a, b in zip(v, u)]

    basis = []
    for v in cols:
        for u, norm in basis:
            v = reject(v, u, norm)
        norm = dot(v, v)
        if norm:
            x = reject(x, v, norm)
            basis.append((v, norm))
    return x


@lru_cache(maxsize=128)
def row(pi, margins):
    """All coefficients for a row with these state counts."""
    k, n = len(pi), sum(margins)
    orbits = list(product(*(compositions(m, k) for m in margins)))
    diagonal = tuple(tuple(m if i == j else 0 for j in range(k))
                     for i, m in enumerate(margins))
    weights = [prod(map(multiplicity, t)) for t in orbits]
    unit = [F(v == diagonal) for v in orbits]
    moments = [[touchard_values(n, s*t) for t in pi] for s in pi]
    cols = ([aggregate(v, t, moments) for v in orbits] for t in orbits)
    return dict(zip(orbits, sweep(cols, unit, weights)))


def entry(pi, x, y):
    pi = tuple(map(F, pi))
    if not pi:
        raise ValueError("empty state space")
    index = table(x, y, len(pi))
    return row(pi, counts(x, len(pi)))[index]


def score(pi, patterns):
    n = len(patterns)
    if n < 2:
        raise ValueError("the pair score requires at least two sites")
    return sum(entry(pi, x, y) for i, x in enumerate(patterns)
               for y in patterns[:i]) / (n * (n - 1) // 2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text(), parse_float=F)
    pi = tuple(map(F, data["pi"]))
    if min(pi) < 0 or sum(pi) != 1:
        raise ValueError("stationary frequencies must be nonnegative and sum to one")
    if "sites" in data:
        print(json.dumps({"score": str(score(pi, data["sites"]))}))
    else:
        x, y = data["x"], data["y"]
        result = {"entry": str(entry(pi, x, y)), "table": table(x, y, len(pi))}
        print(json.dumps(result))


if __name__ == "__main__":
    main()
