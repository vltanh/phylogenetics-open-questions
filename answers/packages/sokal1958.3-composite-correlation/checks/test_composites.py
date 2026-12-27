"""Exact target checks, explicit vector aggregates and enumerated height repairs."""
from fractions import Fraction as F
from itertools import product
from math import sqrt
from random import Random
from composites import variance_bounds,attain,positive_semidefinite,merge,repair,two_group_upper


def witness(c,sizes,inside,between,v):
    assert all(x > 0 and a <= x <= b for x,(a,b) in
               zip(v,(variance_bounds(n,i) for n,i in zip(sizes,inside))))
    for (i,j),(a,b) in between.items():
        t = c[i][j]
        if t == 0:
            assert a <= 0 <= b
        else:
            low,high = sorted([F(a)/t,F(b)/t])
            assert high > 0 and max(low,0)**2 <= v[i]*v[j] <= high**2


def target_checks():
    total = 0
    inside = [(-1,1),(F(1,4),1),(F(-1,2),F(-1,4)),(F(1,2),F(1,2))]
    between = [(-1,1),(0,F(1,3)),(F(-2,3),F(-1,6)),(F(1,3),F(1,3)),(0,0)]
    for m,n,a,b,band,t in product([1,2,5],[1,3,6],inside,inside,between,[-1,F(-1,2),0,F(1,3),1]):
        c = [[1,F(t)],[F(t),1]]
        l,h = variance_bounds(m,a)
        f,g = variance_bounds(n,b)
        if t:
            q,r = sorted(F(x)/t for x in band)
            should = (h>0 and g>0 and r>0 and
                      max(l*f,max(q,0)**2) <= min(h*g,r**2) and min(h*g,r**2)>0)
        else:
            should = h>0 and g>0 and band[0] <= 0 <= band[1]
        v = attain(c,[m,n],[a,b],{(0,1):band})
        assert (v is not None) == should, (m,n,a,b,band,t,v)
        if should:
            witness(c,[m,n],[a,b],{(0,1):band},v)
        total += 1
    rng = Random(1958)
    # Rational unit circle Gram matrix and rational raw standard deviations.
    for p in range(3,8):
        for _ in range(30):
            pars = [F(rng.randrange(-4,5),3) for i in range(p)]
            vec = [((1-z*z)/(1+z*z),2*z/(1+z*z)) for z in pars]
            c = [[a*x+b*y for x,y in vec] for a,b in vec]
            sizes = [rng.randrange(2,6) for i in range(p)]
            s = [F(rng.randrange(1,10),10) for i in range(p)]
            bounds = [((n*x*x-1)/(n-1),)*2 for n,x in zip(sizes,s)]
            outer = {(i,j):(c[i][j]*s[i]*s[j],)*2 for i in range(p) for j in range(i+1,p)}
            v = attain(c,sizes,bounds,outer)
            assert v == [x*x for x in s]
            witness(c,sizes,bounds,outer,v)
            total += 1
    c = [[1 if i==j else F(1,2) for j in range(4)] for i in range(4)]
    # An inconsistent cycle of four prescribed pair products, pairwise individually attainable.
    outer = {(i,j):(-1,1) for i in range(4) for j in range(i+1,4)}
    for i,j,x in [(0,1,F(1,4)),(1,2,F(1,4)),(2,3,F(1,4)),(0,3,F(3,8))]:
        outer[i,j] = x,x
    assert attain(c,[2]*4,[(-1,1)]*4,outer) is None
    assert not positive_semidefinite([[1,-1,-1],[-1,1,-1],[-1,-1,1]])
    assert abs(two_group_upper(2,1,.9,.9,.9)-.9233805168766387)<1e-12
    return total


def check_merges():
    rng = Random(1913)
    dot = lambda a,b:sum(x*y for x,y in zip(a,b))
    def normalize(v):
        return [x/sqrt(dot(v,v)) for x in v]
    count = 0
    for n in range(3,24):
        vec = {i:normalize([rng.randrange(1,100) for _ in range(7)]) for i in range(n)}
        matrix = {i:{j:dot(x,y) for j,y in vec.items()} for i,x in vec.items()}
        tag = n
        while len(vec) >= 2:
            group = rng.sample(list(vec),rng.randrange(2,min(5,len(vec))+1))
            new = normalize([sum(vec[g][j] for g in group) for j in range(7)])
            merge(matrix,group,tag)
            for x in group:
                del vec[x]
            vec[tag] = new
            assert all(abs(matrix[i][j]-dot(x,y))<1e-12 for i,x in vec.items() for j,y in vec.items())
            tag += 1
            count += 1
    return count


def check_levels():
    values = [-1,0,1]
    grid = [F(x,2) for x in range(-2,3)]
    total = 0
    for parents in [[None,0,0,1],[None,0,1,2],[None,0,0,0]]:
        possibilities = [f for f in product(grid,repeat=4) if all(f[t]>=f[p] for t,p in enumerate(parents) if p is not None)]
        for y in product(values,repeat=4):
            high,fit,e = repair(parents,y)
            actual = min(max(abs(a-b) for a,b in zip(f,y)) for f in possibilities)
            assert e == actual
            assert max(abs(a-b) for a,b in zip(fit,y)) == actual
            assert all(h<=g for f in possibilities if all(a>=b for a,b in zip(f,y)) for h,g in zip(high,f))
            total += 1
    return total


if __name__ == '__main__':
    print('Interval/PSD target checks:',target_checks())
    print('Prescribed multiway merges:',check_merges())
    print('Exhaustive tree-height fits:',check_levels())
