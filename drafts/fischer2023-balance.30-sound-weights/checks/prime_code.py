"""Exact comparison of prime-log sizes on rooted tree shapes.

A JSON leaf is [] and an internal node is a list of at least two subtrees.
The CLI reads one shape from standard input and returns its integer code
and whether the Colless-like index is zero for a faithful dissimilarity.
"""
from functools import cache
from math import isqrt, prod
import json
import sys


@cache
def primes_through_index(degree):
    primes = []
    candidate = 2
    while len(primes) < degree:
        limit = isqrt(candidate)
        if all(candidate % p for p in primes if p <= limit):
            primes.append(candidate)
        candidate += 1
    return tuple(primes)


def evaluate(tree):
    if not isinstance(tree, (tuple, list)):
        raise ValueError("each vertex must be a list of its children")
    if not tree:
        return 1, True
    if len(tree) == 1:
        raise ValueError("internal outdegrees must be at least two")
    children = [evaluate(child) for child in tree]
    code = primes_through_index(len(tree))[-1] * prod(c for c, _ in children)
    zero = all(zero and c == children[0][0] for c, zero in children)
    return code, zero


if __name__ == "__main__":
    code, zero = evaluate(json.load(sys.stdin))
    print(json.dumps({"code": code, "zero_index": zero}))
