"""Cross-check exact moment propagation and the finite representation witnesses."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
import json
from math import factorial, prod
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"code"))
from moments import MomentSpace, balance_statistics, basis_coordinates, scan


LEAF="."


def fork(a,b):
    return tuple(sorted((a,b),key=repr))


def leaf_splits(t):
    if t==LEAF:
        yield fork(LEAF,LEAF)
    else:
        a,b=t
        yield from (fork(x,b) for x in leaf_splits(a))
        yield from (fork(a,x) for x in leaf_splits(b))


@cache
def counts(t):
    if t==LEAF:
        return 1,0,Counter(),Counter({0:1})
    a,b=t
    i,h,H,L=counts(a)
    j,k,J,M=counts(b)
    height=1+max(h,k)
    profile=H+J
    profile[i+j,height]+=1
    return i+j,height,profile,Counter({d+1:w for d,w in (L+M).items()})


def direct(t):
    n,h,H,L=counts(t)
    S=sum(d*w for d,w in L.items())
    Z=sum(d*d*w for d,w in L.items())
    B1=sum(F(w,k) for (m,k),w in H.items() if m<n)
    B2=sum(F(d*w,2**d) for d,w in L.items())
    return B1,B2,h,S,F(Z,n)-F(S,n)**2


def empirical(law,func):
    vectors={t:func(t) for t in law}
    d=len(next(iter(vectors.values())))
    mass=sum(law.values())
    mean=[sum(F(w,mass)*vectors[t][i] for t,w in law.items()) for i in range(d)]
    cov=[[sum(F(w,mass)*vectors[t][i]*vectors[t][j] for t,w in law.items())-mean[i]*mean[j]
          for j in range(d)] for i in range(d)]
    return mean,cov


def affine_rank(profiles):
    pivots={}
    for p in profiles:
        row=[F(1)]+list(map(F,p))
        for i in range(len(row)):
            value=row[i]
            if not value:
                continue
            if i not in pivots:
                pivots[i]=[w/value for w in row]
                break
            row[i:]=[a-value*b for a,b in zip(row[i:],pivots[i][i:])]
    return len(pivots)



def verify_affine_scan(trees, n):
    """Evaluate each tree first and compare all exact-height raw moments."""
    leaf = (F(2), F(-1))
    matrix = ((F(1, 2), 1), (-1, F(1, 3)))

    def offset(size,h):
        return (F(h,size), F(size-h,2))

    @cache
    def evaluate(t):
        if t == LEAF:
            return leaf
        a,b = map(evaluate,t)
        return tuple(sum(c*(x+y) for c,x,y in zip(row,a,b)) + toll
                     for row,toll in zip(matrix,offset(*counts(t)[:2])))

    space = MomentSpace(2,3)
    for h,table in scan(n,space,leaf,matrix,offset):
        expected = tuple(sum(F(w,factorial(n-1))*prod(x**p for x,p in zip(evaluate(t),alpha))
                             for t,w in trees.items() if counts(t)[1] == h)
                         for alpha in space.indices)
        assert table[n] == expected

def main():
    mass_checked=0
    moment_checks=0
    coordinate_checks=0
    trees={LEAF:1}
    for n in range(1,11):
        assert sum(trees.values())==factorial(n-1)
        mass_checked+=sum(trees.values())
        names,heights,mean,cov=balance_statistics(n)
        assert (mean,cov)==empirical(trees,direct)
        seen=Counter()
        for t,w in trees.items():
            seen[counts(t)[1]]+=w
        assert heights=={h:F(w,factorial(n-1)) for h,w in seen.items()}
        harmonic = sum(F(1,k) for k in range(1,n+1))
        assert mean[1]==harmonic-F(1,n)
        assert mean[4]==F(2*(n+1),n)*harmonic+F(1,n)-5
        if n<=6:
            verify_affine_scan(trees,n)
        if n<=5:
            profiles={tuple(counts(t)[3][i] for i in range(n)) for t in trees}
            assert affine_rank(profiles)==len(profiles)==len(trees)
        if n<=8:
            def basis(t):
                _,_,H,L=counts(t)
                return H[2,1],H[4,3],L[2],L[3],L[4]
            assert basis_coordinates(n,[(2,1),(4,3)],[2,3,4])==empirical(trees,basis)
            coordinate_checks+=1
        moment_checks+=1
        if n<10:
            grown=Counter()
            for tree,w in trees.items():
                for successor in leaf_splits(tree):
                    grown[successor]+=w
            trees=grown

    cherry=fork(LEAF,LEAF)
    pitchfork=fork(LEAF,cherry)
    balanced4=fork(cherry,cherry)
    comb4=fork(LEAF,pitchfork)
    first=fork(balanced4,cherry)
    second=fork(pitchfork,pitchfork)
    assert counts(first)[3]==counts(second)[3] and direct(first)[0]-direct(second)[0]==F(1,2)
    one=fork(fork(balanced4,LEAF),LEAF)
    two=fork(fork(pitchfork,cherry),LEAF)
    three=fork(comb4,cherry)
    four=first
    for n in range(6,22):
        assert counts(one)[3]+counts(four)[3]==counts(two)[3]+counts(three)[3]
        var=lambda t:direct(t)[4]
        height=lambda t:counts(t)[1]
        assert var(one)+var(four)-var(two)-var(three)==F(-4,n*n)
        assert height(one)+height(four)-height(two)-height(three)==-1
        one,two,three,four=(fork(t,LEAF) for t in (one,two,three,four))

    ca=fork(balanced4,LEAF)
    cb=fork(pitchfork,cherry)
    first=fork(fork(ca,LEAF),cb)
    second=fork(fork(cb,LEAF),ca)
    assert counts(first)[2]==counts(second)[2]
    assert direct(first)[1]-direct(second)[1]==F(1,16)
    assert direct(first)[4]-direct(second)[4]==F(22,121)
    _,_,m,c=balance_statistics(6)
    assert m[0]==F(257,90) and c[0][0]==F(2257,16200)
    print(json.dumps({"forward_histories":mass_checked,"full_joint_moment_tables":moment_checks,
                      "joint_basis_coordinate_tables":coordinate_checks,
                      "affine_obstruction_leaf_sizes":16,
                      "six_leaf_B1_B2_covariance":str(c[0][1]),
                      "same_depth_B1_contrast":"1/2",
                      "same_height_number_B2_contrast":"1/16"},indent=2))


if __name__=="__main__":
    main()
