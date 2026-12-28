#!/usr/bin/env python3
"""Independent exact checks: genotype enumeration, spectra, doses, and word laws.

All arithmetic uses Fraction. Finite checks do not prove the general theorems.
The exported binomial_upper_tail function is an exact model-conditional calculator.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod
import json


def selected_genotype_sample(a, h, b, x):
    """Weight Hardy-Weinberg genotypes, then sample either chromosome."""
    genotypes = ((0, (1-x)**2, a), (1, 2*x*(1-x), h), (2, x*x, b))
    mass = sum(frequency*fitness for _, frequency, fitness in genotypes)
    return sum(frequency*fitness*F(copies, 2) for copies, frequency, fitness in genotypes)/mass


def enumerate_patterns(a, h, b, x, z):
    q = selected_genotype_sample(a, h, b, x)
    probs = {}
    for p1, p2, p3 in product((0, 1), repeat=3):
        probs[p1,p2,p3] = (x if p1 else 1-x)*(q if p2 else 1-q)*(z if p3 else 1-z)
    assert sum(probs.values()) == 1
    return probs[0,1,1], probs[1,0,1]


def uvw(a, h, b, x):
    return a*(1-x)+h*x, h*(1-x)+b*x, a*(1-x)**2+2*h*x*(1-x)+b*x*x


def contrast(A, B):
    assert A+B > 0
    return (A-B)/(A+B)


def tilt(r, x):
    return r*x/(1-x+r*x)


def binomial_upper_tail(m, k, dose):
    """P(K >= k | m independent informative loci, common positive odds dose)."""
    if not isinstance(m, int) or m < 0 or dose <= 0:
        raise ValueError("m must be nonnegative and dose positive")
    p = F(dose)/(1+F(dose))
    return sum((F(comb(m, j))*p**j*(1-p)**(m-j) for j in range(max(0,k), m+1)), F(0))


def main():
    fits = (F(1,4), F(1,2), F(1), F(2), F(4))
    xs = tuple(F(i, 7) for i in range(1,7))
    records = []
    counts = defaultdict(int)
    for a,h,b,x,z in product(fits, fits, fits, xs, (F(1,3), F(1))):
        A,B = enumerate_patterns(a,h,b,x,z)
        u,v,W = uvw(a,h,b,x)
        t = z*x*(1-x)/W
        assert (A,B) == (t*v,t*u)
        assert u*A-v*B == 0
        L,H = (h-a)/(h+a), (b-h)/(b+h)
        d = contrast(A,B)
        if a*b == h*h:
            assert d == L == H
        else:
            assert min(L,H) < d < max(L,H)
        records.append((a,h,b,x,z,A,B))
        counts['enumerated_genotype_loci'] += 1
    for a,h,b in product(fits, repeat=3):
        for phase in range(1,6):
            spectrum = [(F(i+1), xs[(i+phase)%len(xs)], F((i%2)+1,3)) for i in range(6)]
            A=B=U=V=F(0)
            for w,x,z in spectrum:
                ai,bi = enumerate_patterns(a,h,b,x,z)
                u,v,W = uvw(a,h,b,x)
                t=w*z*x*(1-x)/W
                A += w*ai; B += w*bi; U += t*(1-x); V += t*x
            M=((h-a)*U+(b-h)*V)/((h+a)*U+(b+h)*V)
            assert contrast(A,B)==M
            p=V/(U+V)
            ai,bi=enumerate_patterns(a,h,b,p,F(1))
            assert contrast(ai,bi)==M
            counts['heterogeneous_spectra'] += 1
        for theta in (F(1,10),F(1,3),F(1,2),F(9,10)):
            U=(1-theta)/(h+a); V=theta/(b+h); p=V/(U+V)
            ai,bi=enumerate_patterns(a,h,b,p,F(1))
            assert contrast(ai,bi)==(1-theta)*(h-a)/(h+a)+theta*(b-h)/(b+h)
            counts['exact_interval_realizations'] += 1
    for length in range(6):
        for factors in product((F(1,2),F(1),F(2)),repeat=length):
            R=prod(factors,start=F(1))
            for x in (F(1,9),F(2,5),F(8,9)):
                q=x
                for r in factors:
                    q=selected_genotype_sample(F(1),r,r*r,q)
                assert q==tilt(R,x)
                A=(1-x)*q; B=x*(1-q)
                assert contrast(A,B)==(R-1)/(R+1)
                counts['finite_generation_paths']+=1
    for r,s,x in product(fits,fits,xs):
        q1=selected_genotype_sample(F(1),r,r*r,x)
        q2=selected_genotype_sample(F(1),s,s*s,x)
        A=(1-q1)*q2; B=q1*(1-q2)
        assert r*A==s*B
        assert contrast(A,B)==(s-r)/(s+r)
        counts['two_sister_cases']+=1
    for a,b,c,d in product(fits, repeat=4):
        ratios=[]
        for x in (F(1,4),F(1,2),F(3,4)):
            q1=selected_genotype_sample(a,F(1),b,x)
            q2=selected_genotype_sample(c,F(1),d,x)
            A=(1-q1)*q2; B=q1*(1-q2)
            ratios.append(A/B)
        is_constant=len(set(ratios))==1
        classified=(a==c and b==d) or (a*b==1 and c*d==1)
        assert is_constant==classified
        if classified:
            for x in xs:
                q1=selected_genotype_sample(a,F(1),b,x)
                q2=selected_genotype_sample(c,F(1),d,x)
                assert (1-q1)*q2==ratios[0]*q1*(1-q2)
        counts['two_sister_full_classification']+=1
    for R in fits:
        p=R/(1+R)
        for m in range(9):
            mass=defaultdict(F)
            for word in product((0,1),repeat=m):
                likelihood=prod((p if bit else 1-p for bit in word),start=F(1))
                k=sum(word)
                assert likelihood==p**k*(1-p)**(m-k)
                mass[k]+=likelihood
                counts['ordered_words']+=1
            assert sum(mass.values())==1
            for k in range(m+1):
                assert mass[k]==comb(m,k)*p**k*(1-p)**(m-k)
                assert binomial_upper_tail(m,k,R)==sum(v for j,v in mass.items() if j>=k)
                counts['binomial_mass_and_tail_checks']+=1
    for d in (F(i,20) for i in range(-19,20)):
        R=(1+d)/(1-d)
        assert R>0 and (R-1)/(R+1)==d
        counts['no_migration_contrast_realizations']+=1
    print(json.dumps({'status':'PASS','arithmetic':'exact rational','checks':dict(counts),
        'example_tail':{'m':8,'k':6,'dose':2,'value':str(binomial_upper_tail(8,6,F(2)))},
        'limits':'Finite rational examples of the algebraic identities.'},indent=2))

if __name__=='__main__':
    main()
