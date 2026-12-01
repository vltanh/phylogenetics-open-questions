"""Independent path-product and affine-invariant checks for the local shortcut."""
from itertools import combinations_with_replacement
from math import sqrt

import numpy as np


def four_point(p):
    for i, j, k, l in combinations_with_replacement(range(len(p)), 4):
        a, b, _ = sorted((p[i,j]*p[k,l], p[i,k]*p[j,l], p[i,l]*p[j,k]))
        if abs(a-b) > 2e-12:
            return False
    return True


def tripod(rng, target):
    # Add a common pendant length to fix the Euclidean radius. Setting a
    # transmission to zero isolates a label in the reduced forest.
    if rng.random() < .2:
        # Label 1 is the middle vertex of a three-label chain.
        t = target/sqrt(1+sqrt(1+target*target))
        return np.array([[1,t,t*t],[t,1,t],[t*t,t,1]])
    q = rng.uniform(.2, .9, 3)
    if rng.random() < .3:
        q[rng.integers(3)] = 0
    elif rng.random() < .3:
        q[rng.integers(3)] = 1
    off = np.outer(q,q)
    np.fill_diagonal(off,0)
    off *= target / (np.linalg.norm(off)/sqrt(2))
    return np.eye(3)+off


def hier(n, rng, target):
    # Random nested partitions, with optional zero top level.
    p = np.eye(n)
    blocks = [[i] for i in range(n)]
    levels = sorted(rng.uniform(.07, .8, n-1), reverse=True)
    if rng.random() < .5:
        levels[-1] = 0
    for level in levels:
        i,j = sorted(rng.choice(len(blocks),2,replace=False), reverse=True)
        left,right = blocks.pop(i),blocks.pop(j)
        p[np.ix_(left,right)] = level
        p[np.ix_(right,left)] = level
        blocks.append(left+right)
    off = p-np.eye(n)
    return np.eye(n) + target*off/(np.linalg.norm(off)/sqrt(2))


def chord_length(a,b,nodes,weights):
    delta=b-a
    speeds=[]
    for s in nodes:
        p=(1-s)*a+s*b
        assert four_point(p)
        v=np.linalg.solve(p,delta)
        speeds.append(sqrt(np.trace(v@v)))
    return np.dot(weights,speeds)


def main():
    rng=np.random.default_rng(279)
    nodes,weights=np.polynomial.legendre.leggauss(12)
    nodes,weights=(nodes+1)/2,weights/2
    largest=0
    cases=0
    for n in (3,4,6,8):
        d=n*(n-1)//2
        for _ in range(48):
            r=rng.uniform(.0001,.009)
            gen=(lambda: tripod(rng,r)) if n==3 else (lambda: hier(n,rng,r))
            x,y=gen(),gen()
            c=np.full((n,n),r/d)
            np.fill_diagonal(c,1)
            assert four_point(x) and four_point(y) and four_point(c)
            lower=sum(np.linalg.norm(np.log(np.linalg.eigvalsh(p))) for p in (x,y))
            shortcut=sum(chord_length(p,c,nodes,weights) for p in (x,y))
            assert shortcut < lower
            for p in (x,y):
                assert np.linalg.norm(p-c)**2 <= 2*r*r*(1-1/d)+1e-14
            cases+=1
            largest=max(largest,shortcut/lower)
    for r in (.001,.009):
        for c in (0,r/3,r/2):
            assert np.isclose((r-c)**2+2*c*c,2*r*r/3+3*(c-r/3)**2)
    t=.02
    leaves=t*np.arange(1,5)
    star=np.outer(leaves,leaves)
    np.fill_diagonal(star,1)
    four_c=np.full((4,4),.001)
    np.fill_diagonal(four_c,1)
    assert four_point(star) and not four_point(.5*star+.5*four_c)
    print(f"{cases} three-taxon or hierarchical sphere pairs; largest observed length ratio {largest:.8f}.")
    print("Every tested chord satisfied all multiplicative four-point conditions.")


if __name__ == "__main__":
    main()
