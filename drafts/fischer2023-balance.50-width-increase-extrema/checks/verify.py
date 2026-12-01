from collections import Counter
from functools import cache
from itertools import zip_longest, combinations_with_replacement
from math import prod
from extrema import maximum, minimizers, threshold, partitions


@cache
def shapes(n, binary):
    if n == 1:
        return ((),)
    result = []
    # For each partition of the total leaf count, take an unordered multiset
    # of already enumerated child shapes at each repeated size.
    for sizes in partitions(n):
        if len(sizes) < 2 or (binary and len(sizes) != 2):
            continue
        candidates = [()]
        for m, mult in Counter(sizes).items():
            groups = list(combinations_with_replacement(shapes(m,binary),mult))
            candidates = [(*prefix,*group) for prefix in candidates for group in groups]
        result.extend(tuple(sorted(cs)) for cs in candidates)
    assert len(result)==len(set(result))
    return tuple(result)


@cache
def levels(t):
    if not t:
        return (1,)
    return (1,*map(sum,zip_longest(*(levels(c) for c in t),fillvalue=0)))


def gain(p):
    return max((b-a for a,b in zip(p,p[1:])),default=0)


PRIMES = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67)
def encode(profile):
    return prod(p**k for p,k in zip(PRIMES,profile,strict=False))


def shift(code):
    new = 1
    for i,p in enumerate(PRIMES[:-1]):
        while code%p == 0:
            code //= p
            new *= PRIMES[i+1]
        if code==1:
            break
    assert code==1
    return new


if __name__ == '__main__':
    for n in range(2,11):
        trees = shapes(n,False)
        assert sum(gain(levels(t))==1 for t in trees)==minimizers(n)
        print(n,minimizers(n),maximum(n))
        for t in trees:
            assert 2*prod(shift(encode(levels(c))) for c in t)==encode(levels(t))
    for n in range(2,17):
        trees = shapes(n,True)
        assert max(gain(levels(t)) for t in trees)==maximum(n)
    # Combine ordered profiles, without enumerating all trees, for further thresholds.
    profiles={1:{(1,)}}
    for n in range(2,23):
        profiles[n] = set()
        for i in range(1,n//2+1):
            for a in profiles[i]:
                for b in profiles[n-i]:
                    profiles[n].add((1,*(x+y for x,y in zip_longest(a,b,fillvalue=0))))
        assert max(map(gain,profiles[n]))==maximum(n)
    assert [threshold(s) for s in range(1,7)] == [4,8,13,16,22,25]
