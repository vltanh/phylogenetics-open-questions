#!/usr/bin/env python3
"""Exact Hilbert-series certificates from the published S5 toric degeneration.
Requires SymPy. No sampling or numerical linear algebra is used.
"""
from collections import defaultdict
from itertools import combinations
from math import comb
from pathlib import Path
import json
import sympy as s

PATTERNS = ['00000','00011','00101','00110','01001','01010','01100','01111',
            '10001','10010','10100','10111','11000','11011','11101','11110']
RELATIONS = [
 ('10111','11000','10100','11011'),
 ('01111','11000','01100','11011'),
 ('01111','10100','01100','10111'),
 ('01111','10010','00011','11110'),
 ('01100','10010','00000','11110'),
 ('00101','11011','00011','11101'),
 ('00101','11000','00000','11101'),
 ('00011','11000','00000','11011'),
 ('00011','10100','00000','10111'),
 ('00011','01100','00000','01111'),
 ('00110','01001','00101','01010')]
A = s.Matrix([
[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
[0,0,1,1,3,3,0,0,1,1,2,2,0,0,1,1],
[0,0,1,3,1,3,0,0,2,0,1,1,1,1,2,0],
[0,0,0,2,0,2,2,2,6,0,0,0,0,0,0,2],
[0,0,2,2,2,2,0,0,2,2,0,0,0,0,2,2],
[1,1,1,1,0,0,0,0,1,1,1,1,0,0,0,0],
[2,1,1,1,1,1,1,0,1,1,1,0,1,0,0,0],
[0,1,0,0,1,1,0,1,1,1,0,1,1,2,1,1],
[0,0,1,0,1,0,1,1,1,0,1,1,1,1,2,1],
[0,0,0,1,0,1,1,1,0,1,1,1,1,1,1,2],
[0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1],
[0,0,0,0,1,1,1,1,0,0,0,0,1,1,1,1],
[0,1,1,1,1,1,1,2,1,1,1,2,1,2,2,2],
[2,1,2,2,1,1,2,1,1,1,2,1,1,0,1,1],
[2,2,1,2,1,2,1,1,1,2,1,1,1,1,0,1],
[2,2,2,1,2,1,1,1,2,1,1,1,1,1,1,0]])
CANONICAL = s.Matrix([6,8,8,10,8,3,4,5,5,5,4,3,8,7,7,7])
CANONICAL_MONOMIAL = ['00000','01010','10001','10111','11101','11110']


def canonical_check():
    idx = {p:i for i,p in enumerate(PATTERNS)}
    assert A.rank() == 10
    assert len({tuple(A[:,i]) for i in range(16)}) == 16
    assert sum((A[:,idx[p]] for p in CANONICAL_MONOMIAL),s.zeros(16,1)) == CANONICAL
    for a,b,c,d in RELATIONS:
        assert A[:,idx[a]] + A[:,idx[b]] == A[:,idx[c]] + A[:,idx[d]]
    for port in range(5):
        ones=sum(int(p[port]) for p in CANONICAL_MONOMIAL)
        assert (6-ones,ones) == ((2,4) if port==0 else (3,3))


def numerator5(port=0):
    """Return bivariate Hilbert numerator over (1-x)^8(1-y)^8.
    Inclusion-exclusion over distinct lcms of a monomial Groebner basis.
    """
    q = s.symbols(' '.join('q'+p for p in PATTERNS))
    d = dict(zip(PATTERNS,q))
    polys = [d[a]*d[b]-d[c]*d[e] for a,b,c,e in RELATIONS]
    gb = s.groebner(polys,*q,order='grevlex')
    leads = [tuple(p.LM(order=gb.order).exponents) for p in gb.polys]
    # Dynamic lcm inclusion-exclusion avoids repeated subset enumeration.
    coeff = {(0,)*16:1}
    for lead in leads:
        update=defaultdict(int)
        for m,c in coeff.items():
            update[tuple(max(a,b) for a,b in zip(m,lead))] -= c
        for m,c in update.items():
            coeff[m]=coeff.get(m,0)+c
            if coeff[m]==0:del coeff[m]
    out=defaultdict(int)
    for m,c in coeff.items():
        a=sum(e for e,p in zip(m,PATTERNS) if p[port]=='0')
        b=sum(e for e,p in zip(m,PATTERNS) if p[port]=='1')
        out[a,b]+=c
    out={ab:c for ab,c in out.items() if c}
    return out,leads,len(gb.polys)


def choose(n,k):
    return comb(n,k) if n>=k and n>=0 else 0


def product_series(i,offset):
    """Numerator of sum_n C(n+offset,3)C(n-i+7,7)t^n,
    denominator (1-t)^11, valid by finite differences of degree10.
    """
    t=s.Symbol('t')
    # Starting at i, the coefficient is a degree10 polynomial in n.
    vals=[choose(n+offset,3)*choose(n-i+7,7) for n in range(i+12)]
    out=[]
    for n in range(i+11):
        out.append(sum((-1)**j*comb(11,j)*vals[n-j] for j in range(min(n,11)+1)))
    assert sum((-1)**j*comb(11,j)*vals[i+11-j] for j in range(12))==0
    return s.Poly(sum(c*t**n for n,c in enumerate(out)),t)


def pair_series(num5):
    t=s.Symbol('t')
    top=s.Poly(0,t)
    for (i,j),c in num5.items():
        top += c*(product_series(i,3)*product_series(j,3)-
                  product_series(i,2)*product_series(j,2))
    quotient,rem=s.div(top,s.Poly((1-t)**7,t))
    assert rem.is_zero
    assert quotient.degree()==8
    assert quotient.nth(0)==1
    assert quotient.nth(8)==32
    return [int(quotient.nth(i)) for i in range(9)]


def main():
    canonical_check()
    num,leads,n = numerator5(0)
    x,y,t=s.symbols('x y t')
    p=sum(c*x**i*y**j for (i,j),c in num.items())
    h=p/(1-x)**8/(1-y)**8
    assert s.cancel(h.subs({x:1/x,y:1/y},simultaneous=True)-x**2*y**4*h)==0
    assert s.cancel(h.subs({x:t,y:t})-(1+6*t+10*t**2+6*t**3+t**4)/(1-t)**10)==0
    glued=pair_series(num)
    data={
      'source':'Cummings-Hollering-Manon, arXiv:2102.03431v1, Example5.5',
      'groebner_basis_size':n,
      'S5_bigraded_numerator_terms':[[i,j,c] for (i,j),c in sorted(num.items())],
      'S4_S5_glued_dimension':15,
      'S4_S5_glued_h_vector':glued,
      'first_canonical_degree':7,
      'first_canonical_dimension':32,
      'checks':['rank10','16distinct rays','11binomial identities','canonical vector',
                'all canonical port degrees','bigraded reciprocity','S5univariate series',
                'exact finite-difference convolution','asymmetric h-vector']}
    path=Path(__file__).with_name('hilbert-certificate.json')
    path.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(data,indent=2))

if __name__=='__main__':main()
