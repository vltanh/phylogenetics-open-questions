"""Exact triangle-free quarnet median of a decorated gall.

The hybrid attachment is H.  A cycle is H, *order, H, up to reversal.
All input and output networks have the same pendant trees and hybrid attachment.
Only the number of leaves in each pendant tree matters for the objective.
Python standard library only.
"""

from collections import Counter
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


def _sizes(ports, sizes, hybrid_size):
    if sizes is None:
        sizes = dict.fromkeys(ports, 1)
    if not isinstance(sizes, dict) or set(sizes) != set(ports):
        raise ValueError("Sizes must specify exactly the ordinary ports")
    if any(type(w) is not int or w < 1 for w in (hybrid_size, *sizes.values())):
        raise ValueError("Every attachment size must be a positive integer")
    return sizes


def distance(left, right, sizes=None, hybrid_size=1):
    """Full unnormalized tf-quarnet Hamming distance, without leaf-quartet listing."""
    if (set(left) != set(right) or len(left) != len(right)
            or len(left) != len(set(left)) or len(right) != len(set(right))):
        raise ValueError("Orders must be permutations of the same ports")
    sizes = _sizes(left, sizes, hybrid_size)
    a, b = ranks(left), ranks(right)
    ans = sum(hybrid_size * prod(sizes[x] for x in q)
              * (middle(a, q) != middle(b, q)) for q in combinations(left, 3))
    ans += sum(prod(sizes[x] for x in q) * (split(a, q) != split(b, q))
               for q in combinations(left, 4))
    return ans


def solve(profile, sizes=None, hybrid_size=1):
    """Return an exact median in O(M d^4 + d^4 2^d) arithmetic operations.

    Here d is the number of nonhybrid ports. There are 2^d DP states.
    Input orders are represented by lists of distinct hashable labels.
    """
    if not profile:
        raise ValueError("A nonempty profile is required")
    ports = tuple(profile[0])
    if len(set(ports)) != len(ports) or len(ports) < 3:
        raise ValueError("A triangle-free gall has at least three nonhybrid ports")
    if any(set(p) != set(ports) or len(p) != len(ports) for p in profile):
        raise ValueError("Every input must order exactly the same ports")
    sizes = _sizes(ports, sizes, hybrid_size)

    def observations():
        for order in profile:
            rank = ranks(order)
            for q in combinations(ports, 3):
                yield tuple(sorted(q, key=rank.__getitem__)), hybrid_size * prod(sizes[x] for x in q)
            for q in combinations(ports, 4):
                yield tuple(sorted(q, key=rank.__getitem__)), prod(sizes[x] for x in q)

    result = solve_rows(ports, observations())
    assert result["score"] == sum(distance(result["order"], p, sizes, hybrid_size)
                                  for p in profile)
    result["taxa"] = hybrid_size + sum(sizes.values())
    return result


def solve_rows(ports, rows, fixed=0):
    """Minimize rows (word, weight) plus a constant disagreement.

    A triple specifies its middle letter opposite H. A quadruple specifies
    the split between its first and last pairs. Weights include multiplicity.
    """
    ports = tuple(ports)
    n = len(ports)
    index = ranks(ports)
    if len(index) != n or n < 3:
        raise ValueError("Require distinct ordinary ports for a triangle-free gall")
    if type(fixed) is not int or fixed < 0:
        raise ValueError("Fixed disagreement must be a nonnegative integer")
    totals, matches = Counter(), Counter()
    for word, weight in rows:
        if type(weight) is not int or weight < 0:
            raise ValueError("Row weights must be nonnegative integers")
        if (len(word) not in (3, 4) or len(set(word)) != len(word)
                or any(x not in index for x in word)):
            raise ValueError("Expected a triple or quadruple of distinct ordinary ports")
        ids = tuple(index[x] for x in word)
        q = tuple(sorted(ids))
        totals[q] += weight
        if len(q) == 3:
            matches[q, ids[1]] += weight
        else:
            for side in (ids[:2], ids[2:]):
                matches[q, frozenset(side)] += weight

    full = (1 << n) - 1

    def step(mask, x):
        left = [i for i in range(n) if mask >> i & 1]
        right = [i for i in range(n) if i != x and not (mask >> i & 1)]
        value = 0
        for a in left:
            for b in right:
                q = tuple(sorted((a, x, b)))
                value += totals[q] - matches[q, x]
            for b, c in combinations(right, 2):
                q = tuple(sorted((a, x, b, c)))
                value += totals[q] - matches[q, frozenset((a, x))]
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
    return {"order": order, "score": fixed + score, "states": dp.cache_info().currsize,
            "nonhybrid_ports": n}


def kendall(left, right):
    a, b = ranks(left), ranks(right)
    return sum((a[x] < a[y]) != (b[x] < b[y]) for x, y in combinations(left, 2))


def anchor_score(order, profile, anchor):
    """One representative from H and O gives the coefficient of K^2."""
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
    parser.add_argument("input", help="JSON with profile or ports and rows")
    args = parser.parse_args()
    with open(args.input) as f:
        obj = json.load(f)
    if "profile" in obj:
        if set(obj) - {"profile", "sizes", "hybrid_size"}:
            raise ValueError("Unexpected network profile fields")
        result = solve(obj["profile"], obj.get("sizes"), obj.get("hybrid_size", 1))
    else:
        if set(obj) - {"ports", "rows", "fixed"}:
            raise ValueError("Unexpected weighted row fields")
        result = solve_rows(obj["ports"], obj["rows"], obj.get("fixed", 0))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
