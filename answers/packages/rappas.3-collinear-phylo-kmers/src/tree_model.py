#!/usr/bin/env python3
"""Exact finite-tree example and full-profile likelihoods for rappas.3.

DNA is encoded A,C,G,T = 0,1,2,3. The three reference pendant edges
have transition K*K; each midpoint-to-ghost edge has transition K.
This module is separate from the overlap-aware anchor optimizer.
"""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod
import json

DNA = range(4)
B, X, Y = (0, 0, 0), (0, 1, 0), (1, 0, 0)
BUDGET = tuple(F(x, 264) for x in (91, 73, 46, 46))
BETA = F(1024, 1089)


def kernel(a, b):
    return F(5 if a == b else 1, 8)


def double_kernel(a, b):
    return F(7 if a == b else 3, 16)


@cache
def reference_mass(a, b, c):
    return sum((F(1, 4) * double_kernel(z, a) * double_kernel(z, b)
                * double_kernel(z, c) for z in DNA), F(0))


@cache
def midpoint_mass(a, b, c, x):
    return sum((F(1, 4) * kernel(z, x) * kernel(x, a)
                * double_kernel(z, b) * double_kernel(z, c)
                for z in DNA), F(0))


@cache
def posterior(leaf, a, b, c):
    midpoint = tuple(midpoint_mass(a, b, c, x) for x in DNA)
    numerator = (tuple(sum((midpoint[u] * kernel(u, x) for u in DNA), F(0))
                       for x in DNA) if leaf else midpoint)
    return tuple(x / reference_mass(a, b, c) for x in numerator)


def joint(a, b, c, z, u, v, x, y):
    return (F(1, 4) * kernel(z, u) * kernel(u, a) * kernel(u, x)
            * kernel(z, v) * kernel(v, b) * kernel(v, y) * double_kernel(z, c))


def alignment(k, m):
    if type(k) is not int or type(m) is not int or k < 1 or m < 1:
        raise ValueError("k and m must be positive integers")
    return ((B,) * (k - 1) + (X,) + (B,) * (k - 1) + (Y,)) * m + (B,) * (k - 1)


def profile(k, m, leaf=False, branch=False):
    columns = alignment(k, m)
    return tuple(posterior(leaf, b, a, c) if branch else posterior(leaf, a, b, c)
                 for a, b, c in columns)


def word_score(rows, word):
    return prod((row[a] for row, a in zip(rows, word, strict=True)), start=F(1))


def database(k, m, branch=False):
    profiles = [profile(k, m, leaf, branch) for leaf in (False, True)]
    return {word: max(word_score(rows[start:start + k], word)
                      for rows in profiles for start in range(len(rows) - k + 1))
            for word in product(DNA, repeat=k)}


def marker_pair_likelihoods():
    px, py = posterior(True, *X), posterior(True, *Y)
    return tuple((px[a] * py[b], py[a] * px[b]) for a, b in product(DNA, repeat=2))


def bayes_error(m):
    """Exact enumeration for small m; exponential runtime, used only as a check."""
    if type(m) is not int or m < 0:
        raise ValueError("m must be a nonnegative integer")
    pairs = marker_pair_likelihoods()
    return sum((min(prod((pairs[i][0] for i in word), start=F(1)),
                    prod((pairs[i][1] for i in word), start=F(1)))
                for word in product(range(16), repeat=m)), F(0)) / 2


def full_profile_likelihoods(read, k, m):
    """Known-offset, full-length ungapped conditional read likelihoods."""
    rows = profile(k, m, True, False)
    if len(read) != len(rows) or any(type(a) is not int or a not in DNA for a in read):
        raise ValueError("read must contain one DNA state per reference column")
    return (word_score(rows, read), word_score(profile(k, m, True, True), read))


def joint_profile_likelihoods(columns, read):
    """Joint iid reference/read likelihoods at supplied fixed tree parameters."""
    if len(columns) != len(read):
        raise ValueError("reference and read must have equal full lengths")
    if any(len(c) != 3 or any(type(a) is not int or a not in DNA for a in c) for c in columns):
        raise ValueError("each reference column must contain three DNA states")
    if any(type(a) is not int or a not in DNA for a in read):
        raise ValueError("read must contain DNA states")
    return tuple(prod((reference_mass(*c) *
                       (posterior(True, c[1], c[0], c[2])[a] if branch else posterior(True, *c)[a])
                       for c, a in zip(columns, read, strict=True)), start=F(1))
                 for branch in (False, True))


def main():
    result = {
        "status": "Partial",
        "model": "conditional JC full-length ungapped ghost-leaf read, equal branch prior",
        "rows": {ghost: {name: [str(x) for x in posterior(leaf, *column)]
                          for name, column in (("B", B), ("X", X), ("Y", Y))}
                 for ghost, leaf in (("midpoint", False), ("leaf", True))},
        "one_pair_bayes_error": str(bayes_error(1)),
        "constant_tie_error": "1/2",
        "finite_bound": "(1024/1089)^m / 2",
        "note": "The full-profile Bayes predictor is distinct from the anchor optimizer.",
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
