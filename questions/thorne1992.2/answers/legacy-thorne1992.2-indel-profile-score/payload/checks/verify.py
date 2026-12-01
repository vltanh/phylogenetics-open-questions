#!/usr/bin/env python3
"""Independent exact lineage sums, recurrence identities and analytic certificate checks."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
from collections import Counter
import json
import sympy as sp

ROOT=Path(__file__).resolve().parents[1]

def words(alphabet, n):
    return [''.join(t) for k in range(n+1) for t in product(alphabet, repeat=k)]

def compositions(total, parts):
    if parts == 1:
        yield (total,)
    else:
        for k in range(total+1):
            for tail in compositions(total-k,parts-1): yield (k,)+tail

def prod(xs):
    out=F(1)
    for x in xs:out*=x
    return out

def kernel(x,y,b,a,c,R):
    tab={(0,0):F(1)}
    for i in range(len(x)+1):
        for j in range(len(y)+1):
            if not(i or j):continue
            tab[i,j]=(b*tab[i-1,j] if i else 0)+(b*tab[i,j-1] if j else 0)
            if i and j:tab[i,j]+=(a+c*R[x[i-1],y[j-1]])*tab[i-1,j-1]
    return tab[len(x),len(y)]

def positive_lineages(x,y,r,b,p,pi,P):
    """Independent ancestor-family enumeration, without the signed recurrence."""
    answer=F(0)
    for lengths in compositions(len(y),len(x)+1):
        cut=lengths[0]
        weight=(1-b)*b**cut*prod(pi[a] for a in y[:cut])
        for a,n in zip(x,lengths[1:]):
            chunk=y[cut:cut+n];cut+=n
            if n==0:weight*=b/r
            else:
                emitted=prod(pi[q] for q in chunk)
                survive=p*P[a,chunk[0]]*prod(pi[q] for q in chunk[1:])
                deleted=(1-p-b/r)*emitted
                assert deleted>=0
                weight*=(1-b)*b**(n-1)*(survive+deleted)
        answer+=weight
    return (1-r)*r**len(x)*prod(pi[a] for a in x)*answer

def one_row(k,r,b,p,C):
    return (1-r)*(1-b)*b**k*((k+1)*r*(1-b)-(k+1)*b+(k+2)*b*b+C*r*p*(1-b))

def main():
    pi={'A':F(2,5),'B':F(3,5)}
    ws=words('AB',3)
    lineage_cases=scale_cases=row_cases=0
    for d in (2,3,4):
        r=F(d-1,d)
        for u in (F(1,4),F(1,2),F(3,4)):
            b=r*(1-u)/(1-r*u);p=u**d
            for e in (F(1,3),F(2,3),F(1)):
                R={(a,q):F(int(a==q))/pi[q]-1 for a in pi for q in pi}
                P={(a,q):pi[q]*(1+e*R[a,q]) for a in pi for q in pi}
                a=r-(r+1)*b;c=r*p*(1-b)*e
                for x in ws:
                    for y in ws:
                        H=kernel(x,y,b,a,c,R)
                        normalized=(1-r)*(1-b)*H
                        actual=normalized*prod(pi[q] for q in x+y)
                        assert actual==positive_lineages(x,y,r,b,p,pi,P)
                        assert actual>=0
                        lineage_cases+=1
                        for s in (F(2,3),F(5,4)):
                            scaled=kernel(x,y,s*b,s*s*a,s*s*c,R)
                            assert scaled==s**(len(x)+len(y))*H
                            rnew=(s*s*a+s*b)/(1-s*b)
                            lhs=(1-rnew)*(1-s*b)*scaled
                            rhs=H*s**(len(x)+len(y))*(1-2*b*s-a*s*s)
                            assert lhs==rhs
                            scale_cases+=1
                        if len(x)==1 and y:
                            C=sum((P[x[0],q]/pi[q] for q in y),F(0))-len(y)
                            assert normalized==one_row(len(y)-1,r,b,p,C)
                            row_cases+=1
    # General symbolic score certificate, with arbitrary exponent k and arbitrary log(u).
    k,r,b,p,C,z,L=sp.symbols('k r b p C z L')
    v=b*(1-b)/(2*r-(r+1)*b);u=(r-b)/(r*(1-b))
    S=L/(1-r)**2+((1-v)/(r-b)-1/r+v/(1-b))/(1-r)
    f=(1-r)*(1-b)*z*((k+1)*r*(1-b)-(k+1)*b+(k+2)*b*b+C*r*p*(1-b))
    derivative=sp.diff(f,r)+v*sp.diff(f,b)+p*S*sp.diff(f,p)+k*z*v/b*sp.diff(f,z)
    rhs=C*r*p*(1-b)**2*z/(1-r)*(L+2*(1-u)/(1+u))
    assert sp.factor((derivative-rhs).subs(r,(k+2)/(k+4)))==0
    # Universal logarithmic derivative, positivity represented by a square.
    t=sp.symbols('t',positive=True)
    g=sp.log(t)+2*(1-t)/(1+t)
    assert sp.factor(sp.diff(g,t)-(1-t)**2/(t*(1+t)**2))==0
    empirical_cases=0
    for m in range(1,21):
        for h in range(m+1):
            e=F(2,3)
            value=e*(F(h)/F(h+1,m+1)-m)
            assert value==e*F(h-m,h+1)
            if h<m:assert value<0
            empirical_cases+=1
    r=F(3,5);b=F(11,35);p=F(3125,7776);C=-F(1,4)
    assert (r-b)/(r*(1-b))==F(25,36)
    assert p==F(5,6)**5
    witness=one_row(1,r,b,p,C)
    assert witness==F(2615327,67528125)
    assert witness-(1-r)**2*r**3==F(56311,13505625)
    result={'positive_lineage_comparisons':lineage_cases,'exact_scale_comparisons':scale_cases,
            'one_row_marginals':row_cases,'empirical_composition_cases':empirical_cases,
            'symbolic_score_identity':True,'symbolic_log_derivative':True,
            'witness_probability_normalized':str(witness),'witness_gap':str(F(56311,13505625)),
            'lean_compiled':False,'kernel_verified':False}
    (ROOT/'checks/results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
