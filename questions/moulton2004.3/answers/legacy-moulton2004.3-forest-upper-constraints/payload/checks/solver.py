#!/usr/bin/env python3
"""Exact finite split-system routines; standard library only.

A taxon set is a positive integer bit mask. A component is (block, splits),
where a split is represented by min(side, block ^ side). A forest is a tuple
of components partitioning (1 << n) - 1. These are all semilabelled trees,
including coincident labels: pendant splits need not be present.
The generic solver is exponential; the common-partition join is polynomial.
"""
from functools import lru_cache
from itertools import combinations, product
import argparse
import json


def canonical(side, block):
    return min(side, block ^ side)


def split_compatible(s, t, block):
    return not all((s & t, s & (block ^ t), (block ^ s) & t,
                    (block ^ s) & (block ^ t)))


def valid(forest, n):
    universe = (1 << n) - 1
    seen = 0
    for block, splits in forest:
        if not block or block & ~universe or block & seen:
            return False
        seen |= block
        if len(set(splits)) != len(splits):
            return False
        if any(not (s and s < block and s & block == s and canonical(s, block) == s)
               for s in splits):
            return False
        if not all(split_compatible(s, t, block) for s, t in combinations(splits, 2)):
            return False
    return seen == universe


def partitions(labels):
    if not labels:
        yield ()
        return
    x, *rest = labels
    for p in partitions(rest):
        yield tuple(sorted((1 << x,) + p))
        for i, block in enumerate(p):
            yield tuple(sorted(p[:i] + (block | (1 << x),) + p[i + 1:]))


@lru_cache(None)
def trees(block):
    candidates = [s for s in range(1, block) if s & block == s and s <= (block ^ s)]
    def visit(i, chosen):
        if i == len(candidates):
            yield tuple(chosen)
            return
        yield from visit(i + 1, chosen)
        s = candidates[i]
        if all(split_compatible(s, t, block) for t in chosen):
            yield from visit(i + 1, chosen + [s])
    return tuple(visit(0, []))


def forests(n):
    return [tuple(zip(p, ts)) for p in partitions(list(range(n)))
            for ts in product(*(trees(block) for block in p))]


def restrict(splits, block, subset):
    return {canonical(s & subset, subset) for s in splits
            if s & subset and (block ^ s) & subset}


def separates(split, a, b):
    return ((a & split == a and b & split == 0)
            or (b & split == b and a & split == 0))


def below(lower, upper):
    """Literal O1, O2(i), O2(ii) on the finite split-system representation."""
    for block, splits in lower:
        containers = [(a, ts) for a, ts in upper if block & a == block]
        if len(containers) != 1:
            return False
        a, ts = containers[0]
        if not set(splits) <= restrict(ts, a, block):
            return False
    for (b, _), (c, _) in combinations(lower, 2):
        for a, ts in upper:
            if b & a == b and c & a == c:
                if not any(separates(s, b, c) for s in ts):
                    return False
    return True


def constraints(forest):
    answer = {(s, block ^ s) for block, splits in forest for s in splits}
    answer.update((b, c) for (b, _), (c, _) in combinations(forest, 2))
    return answer


def atomize(demand, n):
    a, b = demand
    if not a or not b or a & b:
        raise ValueError('The sides must be nonempty and disjoint')
    blocks = [a, b] + [1 << i for i in range(n) if not (a | b) & (1 << i)]
    return tuple((block, ()) for block in sorted(blocks))


def maximal_trees(n):
    if n == 1:
        return [((1, ()),)]
    universe = (1 << n) - 1
    return [((universe, t),) for t in trees(universe) if len(t) == 2 * n - 3]


def join_same_partition(family):
    """Return the least upper forest, or None for incompatibility.

    Raise ValueError for empty families or different component partitions.
    The comparison stage is quadratic in the total number of input splits,
    with constant-size machine-word masks, or O(n) per arbitrary-size bitset.
    """
    if not family:
        raise ValueError('The common-partition join requires a nonempty family')
    first = tuple(block for block, _ in family[0])
    if any(tuple(block for block, _ in f) != first for f in family):
        raise ValueError('Input component partitions differ')
    joined = []
    for index, block in enumerate(first):
        union = sorted({s for f in family for s in f[index][1]})
        if not all(split_compatible(s, t, block) for s, t in combinations(union, 2)):
            return None
        joined.append((block, tuple(union)))
    return tuple(joined)


def find_upper(family, n):
    """Exponential exact reference solver; returns a maximal tree witness."""
    for t in maximal_trees(n):
        if all(below(f, t) for f in family):
            return t
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON object with n and family fields')
    parser.add_argument('--same-partition', action='store_true')
    args = parser.parse_args()
    data = json.load(open(args.input))
    family = [tuple((b, tuple(ss)) for b, ss in f) for f in data['family']]
    if not all(valid(f, data['n']) for f in family):
        raise SystemExit('Invalid forest input')
    result = (join_same_partition(family) if args.same_partition
              else find_upper(family, data['n']))
    print(json.dumps({'upper': result, 'exists': result is not None}))

if __name__ == '__main__':
    main()
