"""Joint width and edge-height under Yule growth and uniform labelled sampling.

The unmarked split and slot transitions were adapted from the Apache-2.0 width
package at 9b427ec399f82a6aa2571012717be209a14ec749.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from math import comb, factorial


def add_histogram(aggregate, hist, multiplier, shift=0):
    for height, weight in hist:
        h = height + shift
        aggregate[h] = aggregate.get(h, 0) + multiplier * weight


def catalan_height_hist(n, cap):
    """Exact height histogram with at most cap internal vertices at every level."""
    @cache
    def ways(slots, forks):
        if forks == 0:
            return ((0, 1),)
        result = {}
        for i in range(1, min(slots, cap, forks) + 1):
            add_histogram(result, ways(2*i, forks-i), comb(slots, i), 1)
        return tuple(result.items())
    result = dict(ways(1, n-1))
    ways.cache_clear()
    return result


def frontier_height_hist(n, cap, model):
    @cache
    def layer(parts):
        if not parts:
            return ((0,1),)
        if len(parts) > cap:
            return ()
        counts = {}
        add_histogram(counts, advance(parts, ()), 1, 1)
        return tuple(counts.items())

    @cache
    def advance(pending, emitted):
        if len(emitted) > cap:
            return ()
        if not pending:
            return layer(emitted)
        size = pending[-1]
        counts = {}
        for i in range(1, size//2 + 1):
            j = size - i
            ways = comb(size-2, i-1) if model == 'yule' else 1
            packed = tuple(sorted(emitted + tuple(x for x in (i,j) if x > 1)))
            add_histogram(counts, advance(pending[:-1], packed), ways*(1 if i == j else 2))
        return tuple(counts.items())
    result = dict(layer((n,)))
    layer.cache_clear()
    advance.cache_clear()
    return result


def joint_law(n, model):
    if n < 2 or model not in ('yule','uniform'):
        raise ValueError("n >= 2 and yule or uniform model required")
    previous = {}
    law = {}
    for cap in range(1, n//2+1):
        current = catalan_height_hist(n, cap) if model == 'uniform' else frontier_height_hist(n, cap, model)
        for h, weight in current.items():
            exact = weight - previous.get(h, 0)
            assert exact >= 0
            if exact:
                law[2*cap,h] = exact
        previous = current
    total = factorial(n-1) if model == 'yule' else comb(2*n-2,n-1)//n
    assert sum(law.values()) == total
    return law


def moments(law):
    total = sum(law.values())
    first = sum(Fraction(w,h)*c for (w,h),c in law.items())/total
    second = sum(Fraction(w,h)**2*c for (w,h),c in law.items())/total
    return first, second-first**2


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('leaves',type=int)
    parser.add_argument('model',choices=['uniform','yule'])
    args = parser.parse_args()
    print(*moments(joint_law(args.leaves,args.model)),sep='\n')
