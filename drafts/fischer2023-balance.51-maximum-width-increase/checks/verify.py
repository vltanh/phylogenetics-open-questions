"""Profile and growth enumerators adapted from companion 798d74c7a2b2b37a9970c6b97f28da165c664779, Apache-2.0."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import zip_longest
from gain import law, uniform_cap, split_cap, moments


def add_profiles(a,b):
    return (1,*[x+y for x,y in zip_longest(a,b,fillvalue=0)])


@cache
def profiles(n):
    # Count every uniform plane tree by joining an ordered pair of smaller trees.
    if n == 1:
        return {(1,):1}
    result = Counter()
    for i in range(1,n):
        for a,ac in profiles(i).items():
            for b,bc in profiles(n-i).items():
                result[add_profiles(a,b)] += ac*bc
    return result


def grow(t):
    if not t:
        yield ((),())
        return
    for i in (0,1):
        for s in grow(t[i]):
            yield tuple(sorted((s, t[1-i])))


def profile(t):
    return add_profiles(profile(t[0]),profile(t[1])) if t else (1,)


def gain(profile):
    return max(y-x for x,y in zip(profile,profile[1:]))


if __name__ == '__main__':
    yule = {():1}
    for n in range(2,15):
        b = Counter()
        for t,weight in yule.items():
            for child in grow(t):
                b[child] += weight
        yule = b
        uniform = Counter()
        ranked = Counter()
        for p,weight in profiles(n).items():
            uniform[gain(p)] += weight
        for t,weight in yule.items():
            ranked[gain(profile(t))] += weight
        assert uniform == law(n,'uniform')
        assert ranked == law(n,'yule')
        for c in range(0,n//2+1):
            assert uniform_cap(n,c) == split_cap(n,c,'uniform')
    for model in ('uniform','yule'):
        print(model,4,moments(law(4,model)))
    assert moments(law(4,'uniform')) == (Fraction(6,5),Fraction(4,25))
    assert moments(law(4,'yule')) == (Fraction(4,3),Fraction(2,9))
    for model,n in (('uniform',100),('yule',32)):
        distribution = law(n,model)
        print(model,n,len(distribution),*[round(float(z),12) for z in moments(distribution)])
