#!/usr/bin/env python3
"""Independent exact shape enumeration and all-order algebra certificates."""
from fractions import Fraction as F
from functools import lru_cache
from collections import defaultdict
from math import factorial, prod
from pathlib import Path
import json
import sympy as s
from cherry_tv import laws, summary, tv


@lru_cache(None)
def shapes(n):
    if n == 1:
        return ('x',)
    out = set()
    for i in range(1, n):
        for a in shapes(i):
            for b in shapes(n-i):
                # Canonical nonplane children; strings give an unambiguous order.
                out.add('(' + min(a,b) + ',' + max(a,b) + ')')
    return tuple(sorted(out))


@lru_cache(None)
def parse(t):
    if t == 'x':
        return None
    depth = 0
    for i in range(1,len(t)-1):
        depth += (t[i]=='(') - (t[i]==')')
        if t[i] == ',' and depth == 0:
            return t[1:i], t[i+1:-1]
    raise ValueError(t)


@lru_cache(None)
def attributes(t):
    """Leaves, cherries, automorphism order, Yule probability, root-removal delta."""
    if t == 'x':
        return 1, 0, 1, F(1), 0
    a,b = parse(t)
    na,ca,aa,ya,_ = attributes(a)
    nb,cb,ab,yb,_ = attributes(b)
    n = na+nb
    cherries = ca+cb+(na==1 and nb==1)
    automorphisms = aa*ab*(2 if a==b else 1)
    yule = F(1 if a==b else 2,n-1)*ya*yb
    delta = 0
    if n >= 4:
        if na==1:
            delta = int('x' in parse(b))
        elif nb==1:
            delta = int('x' in parse(a))
    return n,cherries,automorphisms,yule,delta


def main():
    d = laws(160)
    count = 0
    for n in range(4,161):
        assert summary(n,d)['comparison']
        for name in d:
            p=d[name][n]
            assert sum(p.values(),F(0))==1
            assert all(v>0 and 1<=k<=n//2 for k,v in p.items())
        factor=F(4,(n-1)*(n-2))
        smaller=d['root_y'][n-2]
        for k in range(0,n+2):
            assert d['unroot_y'][n].get(k,0)-d['root_y'][n].get(k,0)==factor*(smaller.get(k-1,0)-smaller.get(k,0))
            count+=1
        # Diagnostic only: the mode simplification uses published unimodality.
        assert tv(d['root_y'][n],d['unroot_y'][n])==factor*max(smaller.values())
        mean=lambda p:sum((k*v for k,v in p.items()),F(0))
        assert mean(d['unroot_p'][n])-mean(d['root_p'][n])==F(n*(n-1),(2*n-5)*(2*n-3))
    shape_count=0
    for n in range(4,13):
        tables={name:defaultdict(F) for name in d}
        total=prod(range(1,2*n-2,2))
        for t in shapes(n):
            _,k,aut,y,delta=attributes(t)
            p=F(factorial(n),aut*total)
            tables['root_y'][k]+=y
            tables['unroot_y'][k+delta]+=y
            tables['root_p'][k]+=p
            tables['unroot_p'][k+delta]+=p
            shape_count+=1
        for name in tables:
            assert dict(tables[name])==d[name][n],(name,n)
    t=s.symbols('t',nonnegative=True)
    expression=s.expand(2*(t+4)*(t+3)**2*(t+2)-4*(2*t+3)*(2*t+5)*(t+2))
    assert s.expand(expression-2*(t+2)*(t**3+2*t**2+t+6))==0
    result={'status':'PASS','recurrence_orders':'4..160',
            'gradient_pointwise_checks':count,'independent_unlabelled_shapes':shape_count,
            'shape_orders':'4..12','comparison_certificate':'2*(t+2)*(t^3+2*t^2+t+6)>0 for t>=0',
            'examples':[summary(n,d) for n in (4,5,6,10,20)],
            'invokes_lean':False,'invokes_kernels':False,
            'scope':'Exact finite computations and symbolic identity; all-order proof is in the paper and the separately kernel-checked Lean library.'}
    Path(__file__).with_name('verification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
