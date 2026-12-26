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

def fragment_sum(x, y, rho, r, b, p, ratios):
    """Sum positive TKF92 families over all fragment cuts, with residue factors removed."""
    n, m = len(x), len(y)
    assert 0 < b < rho < 1 and 0 <= r < 1 and 0 <= p <= 1-b/rho
    # The length law of a geometric run of inserted fragments, without 1-b.
    size = [F(0)] + [(1-r)*r**(i-1) for i in range(1, max(n, m)+1)]
    extra = [F(1)]
    for j in range(1, m+1):
        extra.append(sum(b*size[t]*extra[j-t] for t in range(1, j+1)))
    dead = [b/rho] + [(1-p-b/rho)*(1-b)*extra[j]/b for j in range(1, m+1)]
    dp = [[F(0) for _ in range(m+1)] for _ in range(n+1)]
    for j in range(m+1):
        dp[0][j] = (1-rho)*(1-b)*extra[j]
    for i in range(n):
        for j in range(m+1):
            live = F(1)
            for a in range(1, n-i+1):
                if j+a <= m:
                    live *= ratios[x[i+a-1], y[j+a-1]]
                base = dp[i][j]*rho*size[a]
                if base == 0:
                    continue
                for t in range(m-j+1):
                    family = dead[t]
                    if t >= a:
                        family += p*(1-b)*live*extra[t-a]
                    dp[i+a][j+t] += base*family
    return dp[n][m]


def profile_gap():
    x, y = "A"*7+"G"*7+"CT", "A"*7+"G"*7+"AG"
    pi = {a: F(c, len(x+y)) for a, c in Counter(x+y).items()}
    assert pi == dict(A=F(15,32), G=F(15,32), C=F(1,32), T=F(1,32))
    g, w = F(3,4), F(15,16)
    rho, r = F(16,17), F(1,100)
    # Rational decay and survival at a nearby physical time for direct summation.
    decay = F(16999,17000)
    p = decay**17
    b = rho*(1-decay)/(1-rho*decay)
    def purine(a):
        return a in "AG"

    def f84(freq):
        return {(a, c): (1-g) + g*(1-w)*int(purine(a) == purine(c)) /
                sum(freq[z] for z in freq if purine(z) == purine(c)) +
                g*w*int(a == c)/freq[c] for a in freq for c in freq}

    ratios = f84(pi)
    for a in pi:
        assert sum(pi[c]*ratios[a,c] for c in pi) == 1
    assert prod(ratios[a,c] for a,c in zip(x,y)) == F(9,5)**14 * F(1,4)**2
    growth = rho**16 * (1-r)**16 * F(96,100) * F(9,5)**14 * F(1,4)**2
    assert growth > 72
    h = F(499,500)
    assert (h**30*(16-15*h)**2)/h*(1-(1-h)/4) >= F(2001,2000)
    shift = {a:pi[a]*(h if purine(a) else 16-15*h) for a in pi}
    assert sum(shift.values()) == 1
    for a in pi:
        for c in "AG":
            assert f84(shift)[a,c] == 1-g+(ratios[a,c]-(1-g))/h
    # At zero continuation the positive fragment calculation agrees with the signed recursion.
    contrast = {k: v-1 for k, v in ratios.items()}
    for u,v in (("", ""), ("AG", ""), ("C", "AG"), ("AAG", "ACT"), ("CTAG", "GGAA")):
        signed = (1-rho)*(1-b)*kernel(u, v, b, rho-(rho+1)*b, rho*p*(1-b), contrast)
        assert fragment_sum(u, v, rho, F(0), b, p, ratios) == signed
    length_mass = fragment_sum(x, y, rho, r, b, p, dict.fromkeys(ratios, F(1)))
    assert 0 < length_mass <= 1
    at_pool = fragment_sum(x, y, rho, r, b, p, ratios)
    moved = h**30*(16-15*h)**2*fragment_sum(x, y, rho, r, b, p, f84(shift))
    assert at_pool > 4 and moved > F(2001,2000)*at_pool
    h = F(99,100)
    assert (F(32,15)**4)*3 <= 72 and 3**6 >= 40*17
    assert F(101,100)*F(1007,1000) <= h**26*(16-15*h)**2
    assert F(1007,1000)**6 >= F(40,39)
    return dict(ancestor=x, descendant=y, continuation=str(r), decay=str(decay),
                no_event_growth_lower=str(growth), pooled_normalized=float(at_pool),
                shifted_normalized=float(moved), length_mass=float(length_mass),
                arithmetic="exact rationals, displayed likelihoods rounded")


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
            'fragment_model':profile_gap()}
    (ROOT/'checks/results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
