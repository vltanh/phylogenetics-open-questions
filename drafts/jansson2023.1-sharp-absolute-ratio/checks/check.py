"""Independent all-shape verification, exact algebra, and weighted output checks."""
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import comb
from random import Random
from finite import addresses, fit, full_profile, resolve

rng = Random(70829)


@cache
def shapes(n):
    if n == 1:
        return ((),)
    result = []
    def split(remaining, low, parts):
        if remaining == 0:
            if len(parts) >= 2:
                result.append(tuple(parts))
            return
        for size in range(low[0], remaining+1):
            if size == n:
                continue
            for i,sub in enumerate(shapes(size)):
                if size == low[0] and i<low[1]:
                    continue
                split(remaining-size,(size,i),parts+[sub])
    split(n,(1,0),[])
    return tuple(result)


def internal(tree):
    return 0 if isinstance(tree,int) else 1+sum(map(internal,tree))


def label(shape,n):
    counter = iter(range(n))
    def recurse(t):
        return [recurse(k) for k in t] if t else next(counter)
    return recurse(shape)


def shape_test():
    count = pairs = 0
    for n in range(3,11):
        best = {}
        for s in shapes(n):
            tree = label(s,n)
            paths = addresses(tree)
            q = internal(tree)
            resolved = sum(resolve(paths[a],paths[b],paths[c])
                           for a,b,c in permutations(range(n),3) if a < b)
            best[q] = max(best.get(q,0),resolved)
            count += 1
        for q,v in best.items():
            f,T = full_profile(n,q)
            assert f == v and internal(T)==q
            pairs += 1
    return count, pairs


def algebra_test():
    checks = 0
    for den in range(3,18):
        for i,j in combinations(range(1,den),2):
            if 3*(i+j) > 2*den:
                continue
            s = Fraction(i+j,den)
            for ua,ub in ((0,1),(1,1),(Fraction(2,5),Fraction(3,8))):
                def fun(x):
                    y = s-x
                    return 3*(x*x+y*y)-(2+ua)*x**3-(2+ub)*y**3
                assert max(fun(0),fun(s)) >= fun(Fraction(i,den))
                checks += 1
    for den in range(1,20):
        for a in range(den,den+14):
            c = Fraction(a,den)
            assert 64*c**6 < (4*c*c+1)**3
            checks += 1
    return checks


def weighted_test():
    count = 0
    for n in range(3,9):
        for q in range(2,n):
            for _ in range(3):
                rows = [(*rng.sample(range(n),3),Fraction(rng.randrange(6),rng.randrange(1,5))) for _ in range(8)]
                ans = fit(n,q,rows)
                P = addresses(ans["tree"])
                value = sum(w for a,b,c,w in rows if resolve(P[a],P[b],P[c]))
                assert internal(ans["tree"]) == q and Fraction(ans["score"]) == value
                assert value >= Fraction(ans["sharp_finite_fraction"])*sum(r[3] for r in rows)
                count += 1
    return count


if __name__ == "__main__":
    print("unlabelled shapes and exact finite maxima", shape_test())
    print("rational algebra checks", algebra_test())
    print("exact weighted output instances",weighted_test())
