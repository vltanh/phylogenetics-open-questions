"""Exact triangle-free quarnet median of a decorated gall.

The hybrid attachment is H.  A cycle is H, *order, H, up to reversal.
All input and output networks have the same pendant trees and hybrid attachment.
Only the number of leaves in each pendant tree matters for the objective.
Python standard library only.
"""

from functools import lru_cache
from itertools import combinations
from math import comb, prod
import argparse
import json


def ranks(order):
    return {v: i for i, v in enumerate(order)}


def middle(rank, triple):
    return sorted(triple, key=rank.__getitem__)[1]


def split(rank, quartet):
    q = sorted(quartet, key=rank.__getitem__)
    return frozenset((frozenset(q[:2]), frozenset(q[2:])))


def distance(left, right, sizes=None, hybrid_size=1):
    """Full unnormalized tf-quarnet Hamming distance, without leaf-quartet listing."""
    if (set(left) != set(right) or len(left) != len(right)
            or len(left) != len(set(left)) or len(right) != len(set(right))):
        raise ValueError("Orders must be permutations of the same ports")
    sizes = sizes or {x: 1 for x in left}
    if (type(hybrid_size) is not int or hybrid_size < 1
            or any(type(sizes[x]) is not int or sizes[x] < 1 for x in left)):
        raise ValueError("Every attachment size must be a positive integer")
    a, b = ranks(left), ranks(right)
    ans = sum(hybrid_size * prod(sizes[x] for x in q)
              * (middle(a, q) != middle(b, q)) for q in combinations(left, 3))
    ans += sum(prod(sizes[x] for x in q) * (split(a, q) != split(b, q))
               for q in combinations(left, 4))
    return ans


def solve(profile, sizes=None, hybrid_size=1):
    """Return an exact median in O(M d^4 + d^4 2^d) arithmetic operations.

    Here d is the number of nonhybrid ports. There are 2^d DP states.
    Input orders are represented by lists of distinct JSON-compatible labels.
    """
    if not profile:
        raise ValueError("A nonempty profile is required")
    ports = tuple(profile[0])
    if len(set(ports)) != len(ports) or len(ports) < 3:
        raise ValueError("A triangle-free gall has at least three nonhybrid ports")
    if any(set(p) != set(ports) or len(p) != len(ports) for p in profile):
        raise ValueError("Every input must order exactly the same ports")
    sizes = {x: 1 for x in ports} if sizes is None else sizes
    if (type(hybrid_size) is not int or hybrid_size < 1
            or any(type(sizes[x]) is not int or sizes[x] < 1 for x in ports)):
        raise ValueError("Every attachment size must be a positive integer")
    rank = [ranks(p) for p in profile]
    n = len(ports)
    full = (1 << n) - 1
    triples = {q: {x: hybrid_size * prod(sizes[ports[j]] for j in q)
                        * sum(middle(r, [ports[j] for j in q]) != ports[x] for r in rank)
                    for x in q}
               for q in combinations(range(n), 3)}
    quartets = {}
    for q in combinations(range(n), 4):
        weight = prod(sizes[ports[j]] for j in q)
        qtaxa = [ports[j] for j in q]
        quartets[q] = {}
        for pair in combinations(q, 2):
            shape = frozenset((frozenset(ports[j] for j in pair),
                               frozenset(ports[j] for j in q if j not in pair)))
            quartets[q][frozenset(pair)] = weight * sum(split(r, qtaxa) != shape for r in rank)

    def step(mask, x):
        left = [i for i in range(n) if mask >> i & 1]
        right = [i for i in range(n) if i != x and not (mask >> i & 1)]
        value = 0
        for a in left:
            for b in right:
                value += triples[tuple(sorted((a, x, b)))][x]
            for b, c in combinations(right, 2):
                value += quartets[tuple(sorted((a, x, b, c)))][frozenset((a, x))]
        return value

    choice = {}

    @lru_cache(None)
    def dp(mask):
        if mask == full:
            return 0
        value, x = min((step(mask, j) + dp(mask | (1 << j)), j)
                       for j in range(n) if not (mask >> j & 1))
        choice[mask] = x
        return value

    score = dp(0)
    order, mask = [], 0
    while mask != full:
        x = choice[mask]
        order.append(ports[x])
        mask |= 1 << x
    assert score == sum(distance(order, p, sizes, hybrid_size) for p in profile)
    return {"order": order, "score": score, "states": dp.cache_info().currsize,
            "nonhybrid_ports": n, "taxa": hybrid_size + sum(sizes[x] for x in ports)}


def kendall(left, right):
    a, b = ranks(left), ranks(right)
    return sum((a[x] < a[y]) != (b[x] < b[y]) for x, y in combinations(left, 2))


def anchor_score(order, profile, anchor):
    """One representative from H and O: the coefficient of K^2."""
    rr = ranks(order)
    variables = [x for x in order if x != anchor]
    vv = [ranks((anchor,) + tuple(v)) for v in profile]
    return sum(middle(rr, (anchor, x, y)) != middle(r, (anchor, x, y))
               for r in vv for x, y in combinations(variables, 2))


def unfold(order, anchor):
    """Move O to an endpoint, preserving every same-side anchor answer."""
    i = order.index(anchor)
    return list(order[i + 1:]) + list(reversed(order[:i]))


def amplification(m, voters=4):
    a, b = comb(m, 3), comb(m, 4)
    k = 2 * voters * a + voters * b + 1
    residual = voters * (2 * k * a + b)
    assert residual < k * k
    return k, residual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON with profile, optional sizes and hybrid_size")
    args = parser.parse_args()
    with open(args.input) as f:
        obj = json.load(f)
    print(json.dumps(solve(obj["profile"], obj.get("sizes"), obj.get("hybrid_size", 1)), indent=2))


if __name__ == "__main__":
    main()
