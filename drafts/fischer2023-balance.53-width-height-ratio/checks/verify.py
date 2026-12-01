from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import zip_longest
from ratio import joint_law, catalan_height_hist, frontier_height_hist, moments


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


if __name__ == '__main__':
    yule = {():1}
    for n in range(2,14):
        b = Counter()
        for t,weight in yule.items():
            for child in grow(t):
                b[child] += weight
        yule = b
        uniform = Counter()
        ranked = Counter()
        for p,weight in profiles(n).items():
            uniform[max(p),len(p)-1] += weight
        for t,weight in yule.items():
            p = profile(t)
            ranked[max(p),len(p)-1] += weight
        assert uniform == joint_law(n, 'uniform')
        assert ranked == joint_law(n, 'yule')
        for cap in range(1,n//2+1):
            assert catalan_height_hist(n,cap) == frontier_height_hist(n,cap,'uniform')
    for model in ('uniform','yule'):
        law = joint_law(4,model)
        assert set(law)=={(4,2),(2,3)}
        print(model,4,moments(law))
    assert moments(joint_law(4,'uniform')) == (Fraction(14,15), Fraction(64,225))
    assert moments(joint_law(4,'yule')) == (Fraction(10,9), Fraction(32,81))
    for model,n in (('uniform',48),('yule',26)):
        law = joint_law(n,model)
        print(model,n,len(law),*[round(float(z),12) for z in moments(law)])
