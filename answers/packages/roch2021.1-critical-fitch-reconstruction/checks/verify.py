#!/usr/bin/env python3
"""Exact symbolic and rational checks; not Lean elaboration or a substitute for proof."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb
import sympy as S


def symbolic_checks():
    th, d, u, e, v, z, n, a = S.symbols('th d u e v z n a')
    R = S.Rational
    def combine(x, y):
        d, u = x
        e, v = y
        return (th * ((4-v)*d+(4-u)*e)/6, 3*th**2*d*e/2-u*v/2)
    def law(x):
        d, u = x
        return [(2+u+3*d)/6, (2+u-3*d)/6, (1-u)/3]
    def fitch(i,j):
        return j if i==2 else i if j==2 or i==j else 2
    def channel(P,i):
        return (1+th)*P[i]/2 + (1-th)*P[[1,0,2][i]]/2
    D,U = combine((d,u),(e,v))
    P,Q = law((d,u)),law((e,v))
    for k in range(3):
        actual=sum(channel(P,i)*channel(Q,j)
                   for i in range(3) for j in range(3) if fitch(i,j)==k)
        assert S.expand(actual-law((D,U))[k])==0
    assert S.expand(sum(P)-1)==0
    assert S.expand(P[0]+P[2]/2-(1+d)/2)==0
    vertices=[(0,0),(R(2,3),0),(1,1)]
    def bary(x):
        d,u=x
        return [(2+u-3*d)/2,3*(d-u)/2,u]
    def slacks(x):
        d,u=x
        return [u,d-u,2+u-3*d]
    wa,wb=bary((d,u)),bary((e,v))
    for k in range(3):
        interp=sum(wa[i]*wb[j]*slacks(combine(vertices[i],vertices[j]))[k]
                   for i in range(3) for j in range(3))
        assert S.expand(interp-slacks((D,U))[k])==0
    # Exact Bernstein coefficients certify nonnegativity on theta in [3/4,1].
    for x,y in product(vertices,repeat=2):
        for value in slacks(combine(x,y)):
            poly=S.Poly(S.sympify(value).subs(th,R(3,4)+z/4),z)
            degree=max(0,int(poly.degree())) if not poly.is_zero else 0
            for k in range(degree+1):
                b=sum(poly.nth(j)*R(comb(k,j),comb(degree,j)) for j in range(k+1))
                assert b>=0, (x,y,value,k,b)
    delta=S.symbols('delta')
    assert S.expand(D-th*(2*d+2*e-d*e)/3-
                    th*(d*(e-v)+e*(d-u))/6)==0
    assert S.expand(2*d+2*e-d*e-delta*(4-delta)-
                    (d-delta)*(2-e)-(e-delta)*(2-delta))==0
    theta=3*(n+5)**2/((n+4)*(4*n+19))
    dn=1/(n+4)
    assert S.cancel(dn-theta/3*dn.subs(n,n+1)*(4-dn.subs(n,n+1)))==0
    assert S.cancel(theta-R(3,4)-(15*n+72)/(4*(n+4)*(4*n+19)))==0
    assert S.cancel(R(75,76)-theta-(72*n**2+345*n)/(76*(n+4)*(4*n+19)))==0
    assert S.cancel(R(3,4)+dn-theta-1/(4*(4*n+19)))==0
    # Parametric extension: a>=4, n>=0; a=4 is the original witness.
    family=3*(n+a+1)**2/((n+a)*(4*(n+a)+7-a))
    barrier=(a-3)/(n+a)
    assert S.cancel(barrier-family/3*barrier.subs(n,n+1)*(4-barrier.subs(n,n+1)))==0
    assert S.cancel(family.subs(a,4)-theta)==0
    assert S.cancel((1+barrier.subs(n,0))/2-(1-3/(2*a)))==0
    # Rational positivity after a=4+A: all numerator coefficients are nonnegative.
    A=S.symbols('A')
    for expression in [family-R(3,4),family.subs(n,0)-family,
                       1-family.subs(n,0),R(3,4)+(a+4)/(n+1)-family]:
        numerator,denominator=S.fraction(S.cancel(expression.subs(a,A+4)))
        assert all(c>=0 for c in S.Poly(numerator,n,A).coeffs())
        assert all(c>=0 for c in S.Poly(denominator,n,A).coeffs())
    print('PASS: exact CFN/Fitch polynomial identity, barycentric invariant, 27 vertex slacks')
    print('PASS: scalar barrier identity, fixed and parametric weight certificates')


def theta(n,a=4):
    return F(3*(n+a+1)**2,(n+a)*(4*(n+a)+7-a))


def fitch(i,j):
    return j if i==2 else i if j==2 or i==j else 2


@lru_cache(None)
def message(t,n=0,a=4):
    if t is None:
        return F(1),F(1)
    d,u=message(t[0],n+1,a)
    e,v=message(t[1],n+1,a)
    th=theta(n,a)
    return th*((4-v)*d+(4-u)*e)/6,3*th*th*d*e/2-u*v/2


@lru_cache(None)
def law(t,n=0,a=4):
    if t is None:
        return F(1),F(0),F(0)
    def edge(P):
        p=(1-theta(n,a))/2
        return ((1-p)*P[0]+p*P[1],(1-p)*P[1]+p*P[0],P[2])
    P,Q=edge(law(t[0],n+1,a)),edge(law(t[1],n+1,a))
    ans=[F(0)]*3
    for i,j in product(range(3),repeat=2):
        ans[fitch(i,j)]+=P[i]*Q[j]
    return tuple(ans)


@lru_cache(None)
def cutmass(t,kappa,n=0,a=4):
    if t is None:
        return F(1)
    return theta(n,a)/kappa*(cutmass(t[0],kappa,n+1,a)+cutmass(t[1],kappa,n+1,a))


def cuts(height):
    current=[None]
    for _ in range(height):
        current=[None]+[(l,r) for l in current for r in current]
    return current


def leafcount(t):
    return 1 if t is None else leafcount(t[0])+leafcount(t[1])


def direct_cfn(t,a,root_state):
    """Integrate independent flips on every actual edge, then run Fitch on observed leaves."""
    edges=2*leafcount(t)-2
    result=[F(0)]*3
    for mask in product((0,1),repeat=edges):
        cursor=0
        probability=F(1)
        def visit(s,n,state):
            nonlocal cursor,probability
            if s is None:
                return frozenset([state])
            children=[]
            for child in s:
                flip=mask[cursor]
                cursor+=1
                p=(1-theta(n,a))/2
                probability*=p if flip else 1-p
                children.append(visit(child,n+1,state^flip))
            intersection=children[0]&children[1]
            return intersection if intersection else children[0]|children[1]
        outcome=visit(t,0,root_state)
        index=2 if len(outcome)==2 else 0 if root_state in outcome else 1
        result[index]+=probability
        assert cursor==edges
    return tuple(result)


def rational_checks():
    allcuts=cuts(4)
    for a in (4,5,8,16,50):
        for t in allcuts:
            d,u=message(t,0,a)
            P=law(t,0,a)
            assert 0<=u<=d<=1 and 3*d<=2+u
            assert d>=F(a-3,a)
            assert P==((2+u+3*d)/6,(2+u-3*d)/6,(1-u)/3)
            assert sum(P)==1 and min(P)>=0
            assert P[0]+P[2]/2>=1-F(3,2*a)
            assert cutmass(t,F(3,2),0,a)>=1
    small=[t for t in cuts(3) if leafcount(t)<=4]
    for t in small:
        for a in (4,8):
            for root_state in (0,1):
                assert direct_cfn(t,a,root_state)==law(t,0,a)
    print(f'PASS: {len(allcuts)} cutsets of height at most 4 for each of 5 family parameters')
    print(f'PASS: direct integration over all edge flips on {len(small)} small cutsets, both root states')
    print('NOT RUN: Lean compilation, elaborated axiom audit, Comparator, NanoDa')


if __name__=='__main__':
    symbolic_checks()
    rational_checks()
