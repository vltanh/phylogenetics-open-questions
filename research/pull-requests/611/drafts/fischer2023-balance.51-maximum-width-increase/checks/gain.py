"""Maximum signed increase in successive widths under uniform and Yule sampling.

The unmarked split and slot transitions are adapted from the Apache-2.0
width package at 9b427ec399f82a6aa2571012717be209a14ec749.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from math import comb, factorial


def choose_table(n):
    rows = [[1]]
    for size in range(1, n+1):
        previous = rows[-1]
        rows.append([1, *(previous[i-1]+previous[i] for i in range(1,size)), 1])
    return rows


def uniform_cap(n, cap, choose=None):
    if choose is None:
        choose = choose_table(n)
    @cache
    def ways(slots, forks):
        if forks == 0:
            return 1
        return sum(choose[slots][i] * ways(2*i, forks-i)
                   for i in range(1, min(slots, forks, (slots+cap)//2)+1))
    count = ways(1,n-1)
    ways.cache_clear()
    return count


def split_cap(n, cap, model):
    # The root rise is 1 for n>=2. Further rises equal twice the change
    # in the number of internal vertices between two successive levels.
    if cap < 1:
        return 0

    @cache
    def level(parts):
        return advance(parts, (), len(parts)) if parts else 1

    @cache
    def advance(pending, emitted, original_count):
        if 2*(len(emitted)-original_count) > cap:
            return 0
        if not pending:
            return level(emitted)
        size = pending[-1]
        count = 0
        for i in range(1, size//2+1):
            j = size-i
            weight = comb(size-2,i-1) if model == 'yule' else 1
            new = tuple(sorted(emitted + tuple(k for k in (i,j) if k>1)))
            count += weight*(1 if i==j else 2)*advance(pending[:-1],new,original_count)
        return count
    value = level((n,))
    level.cache_clear()
    advance.cache_clear()
    return value


def law(n, model):
    if n < 2 or model not in ('uniform','yule'):
        raise ValueError('positive-height tree required; choose uniform or yule')
    hist = {}
    prev = 0
    choose = choose_table(n) if model == 'uniform' else None
    for c in [1,*range(2, n//2+1, 2)]:
        weight = uniform_cap(n,c,choose) if model == 'uniform' else split_cap(n,c,model)
        assert weight >= prev
        if weight > prev:
            hist[c] = weight - prev
        prev = weight
    total = comb(2*n-2,n-1)//n if model == 'uniform' else factorial(n-1)
    assert prev == total
    return hist


def moments(hist):
    mass = sum(hist.values())
    first = Fraction(sum(x*c for x,c in hist.items()),mass)
    second = Fraction(sum(x*x*c for x,c in hist.items()),mass)
    return first, second-first**2


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('leaves',type=int)
    parser.add_argument('model',choices=('yule','uniform'))
    args = parser.parse_args()
    print(*moments(law(args.leaves,args.model)),sep='\n')
