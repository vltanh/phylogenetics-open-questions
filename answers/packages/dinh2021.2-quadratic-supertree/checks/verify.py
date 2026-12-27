#!/usr/bin/env python3
"""Independent deterministic checks; these are not a Lean/kernel verification.

Squared geometry uses exact Fractions. Transcendental evaluations use Python's
80-digit Decimal arithmetic. The continuous model is the genuine three-ray
quartet internal-edge space, with literal path metric and exact piecewise
exponential integrals; no information lower bound is built into the model.
"""
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
import json
import random

OUT = Path(__file__).with_name('verification.json')

def dec(x):
    if isinstance(x, Fraction):
        return Decimal(x.numerator) / Decimal(x.denominator)
    return Decimal(str(x))

def nonneg(x, scale=Decimal(1)):
    assert x >= -Decimal('1e-65') * max(Decimal(1), abs(scale)), x

def geometry_checks():
    rng = random.Random(20261129)
    count = 0
    for dimension in (1, 2, 5, 9, 17):
        for _ in range(100):
            a = Fraction(rng.randint(1, 40), 13)
            t = a * Fraction(rng.randint(0, 100), 100)
            # A rational unit vector. In dimension one this is the standard axis.
            u = [Fraction(0)] * dimension
            if dimension == 1:
                u[0] = Fraction(1)
            else:
                u[0], u[1] = Fraction(3, 5), Fraction(4, 5)
            assert sum(v*v for v in u) == 1
            raw = [Fraction(rng.randint(-20, 20), 20) for _ in range(dimension)]
            divisor = max(Fraction(1), sum(abs(v) for v in raw))
            v = [a*x/divisor for x in raw]
            assert sum(x*x for x in v) <= a*a
            for sign in (-1, 1):
                y = [sign*4*a*uu+vv for uu,vv in zip(u,v)]
                ymh = [yy-t*uu for yy,uu in zip(y,u)]
                n0sq, n1sq = sum(x*x for x in y), sum(x*x for x in ymh)
                inner = sum(yy*uu for yy,uu in zip(y,u))
                assert n0sq <= 25*a*a and n1sq <= 36*a*a
                if sign == 1:
                    assert inner >= 3*a and n0sq-n1sq >= 5*a*t
                    gap = dec(n0sq).sqrt()-dec(n1sq).sqrt()
                else:
                    assert inner <= -3*a and n1sq-n0sq >= 6*a*t
                    gap = dec(n1sq).sqrt()-dec(n0sq).sqrt()
                nonneg(gap-dec(t)/3)
                # Both normalizer signs are exercised; beta t/3 <= 1.
                beta = min(Decimal('1.7'), Decimal(3)/(dec(a)+1))
                delta = beta*dec(t)/3
                for b in (Decimal('-2'), Decimal('-0.01'), Decimal(0), Decimal('0.01'), Decimal(2)):
                    z = b-beta*(dec(n1sq).sqrt()-dec(n0sq).sqrt())
                    if (b >= 0 and sign == 1) or (b < 0 and sign == -1):
                        nonneg(abs(z)-delta)
                        nonneg((z/2).exp().__sub__(1)**2-delta**2/16)
                count += 1
    return count

def scalar_checks():
    count = 0
    for numerator in range(-400, 401):
        z = Decimal(numerator)/40
        J, K = ((z/2).exp()-1)**2, z.exp()-1-z
        nonneg(K-J)
        B = abs(z)
        nonneg(B*B*B.exp()-K)
        for delta in (Decimal(0), min(B, Decimal('0.1')), min(B, Decimal(1))):
            nonneg(J-delta*delta/16)
            count += 1
    return count

def exp_integrals(k, lo, hi):
    """Integral of exp(-k*y) and y*exp(-k*y), evaluated analytically."""
    if lo == hi:
        return Decimal(0), Decimal(0)
    if k == 0:
        return hi-lo, (hi*hi-lo*lo)/2
    flo, fhi = (-k*lo).exp(), (-k*hi).exp()
    I = (flo-fhi)/k
    Iy = ((k*lo+1)*flo-(k*hi+1)*fhi)/(k*k)
    return I, Iy

def norm_constant(x, beta, G):
    return (2+(-beta*x).exp()-(-beta*(G-x)).exp()-2*(-beta*(x+G)).exp())/beta

def open_book_information(x, y, beta, G):
    """p is centered at x on ray 0; q at y on ray 0; other rays are literal."""
    Zp, Zq = norm_constant(x,beta,G), norm_constant(y,beta,G)
    affinity, KL, ptotal, qtotal = Decimal(0), Decimal(0), Decimal(0), Decimal(0)
    for ray in range(3):
        cuts = sorted(set((Decimal(0), x, y, G))) if ray == 0 else [Decimal(0), G]
        for lo, hi in zip(cuts,cuts[1:]):
            mid=(lo+hi)/2
            if ray == 0:
                ap, bp = (Decimal(-1),x) if mid<x else (Decimal(1),-x)
                aq, bq = (Decimal(-1),y) if mid<y else (Decimal(1),-y)
            else:
                ap, bp, aq, bq = Decimal(1),x,Decimal(1),y
            Ip,Iyp=exp_integrals(beta*ap,lo,hi)
            Iq,_=exp_integrals(beta*aq,lo,hi)
            Ia,_=exp_integrals(beta*(ap+aq)/2,lo,hi)
            cp,cq=(-beta*bp).exp()/Zp,(-beta*bq).exp()/Zq
            ptotal+=cp*Ip
            qtotal+=cq*Iq
            affinity+=(-beta*(bp+bq)/2).exp()/(Zp*Zq).sqrt()*Ia
            constant=(Zq/Zp).ln()+beta*(bq-bp)
            linear=beta*(aq-ap)
            KL+=cp*(constant*Ip+linear*Iyp)
    nonneg(Decimal('1e-65')-abs(ptotal-1))
    nonneg(Decimal('1e-65')-abs(qtotal-1))
    return 2-2*affinity, KL, Zp, Zq

def continuous_checks():
    count=0
    limits=[]
    G=Decimal(10)
    for x in map(Decimal, ('0.5','1','3','7','9')):
        for beta in map(Decimal, ('0.2','1','3')):
            a=min(x,G-x)/7
            a=min(a,Decimal(3)/beta)
            for factor in map(Decimal, ('-1','-0.2','-0.01','0.01','0.2','1')):
                h=a*factor
                H2,KL,Zp,Zq=open_book_information(x,x+h,beta,G)
                # V_1(a)=2a; the coefficient is derived, not fitted.
                c=2*a*(-5*beta*a).exp()*beta*beta/(144*Zp)
                nonneg(H2-c*h*h)
                nonneg(KL-H2)
                nonneg(4*beta*beta*(2*beta*a).exp()*h*h-KL)
                nonneg(beta*abs(h)-abs((Zp/Zq).ln()))
                count+=1
            H2,KL,_,_=open_book_information(x,x+Decimal('0.00001'),beta,G)
            limits.append({'center':str(x),'beta':str(beta),'H2_over_h2':str(H2/Decimal('1e-10')),
                           'KL_over_h2':str(KL/Decimal('1e-10'))})
    return count,limits

def finite_likelihood_checks():
    """Exact outcome probabilities and likelihood comparisons; Decimal bound."""
    thetas=(-2,-1,0,1,2)
    probs={t:Fraction(2**t,1+2**t) if t>=0 else Fraction(1,1+2**(-t)) for t in thetas}
    p0=probs[0]
    H={t:2-2*(dec(p0*probs[t]).sqrt()+dec((1-p0)*(1-probs[t])).sqrt()) for t in thetas}
    information=min(H[t]/(t*t) for t in thetas if t)
    cases=0
    for k in range(1,9):
        for m in range(1,k+1):
            # k-m observations have identical laws under all parameters and cancel.
            for radius in (1,2):
                error=Fraction(0)
                for successes in range(m+1):
                    mass=Fraction(comb(m,successes))*p0**successes*(1-p0)**(m-successes)
                    likelihood={t:probs[t]**successes*(1-probs[t])**(m-successes) for t in thetas}
                    # Pessimistic tie-breaking: any maximizing far parameter counts.
                    maximum=max(likelihood.values())
                    if any(abs(t)>=radius and v==maximum for t,v in likelihood.items()):error+=mass
                bound=Decimal(len(thetas))*(-information*m*radius*radius/2).exp()
                nonneg(bound-dec(error))
                cases+=1
    # Product half-likelihood identity checked against direct outcome enumeration.
    identities=0
    for m in range(1,5):
        for t in thetas:
            direct=Decimal(0)
            for outcome in product((0,1),repeat=m):
                pp=Fraction(1);qq=Fraction(1)
                for bit in outcome:
                    pp*=p0 if bit else 1-p0
                    qq*=probs[t] if bit else 1-probs[t]
                direct+=dec(pp*qq).sqrt()
            expected=(1-H[t]/2)**m
            nonneg(Decimal('1e-65')-abs(direct-expected))
            identities+=1
    return cases,identities

def chain_checks():
    for t in [Fraction(1),Fraction(15,8),Fraction(17)]:
        for depth in range(65):
            total=sum((t+j+1)/2**j for j in range(depth))
            assert total==2*t+4-(2*t+2*depth+4)/2**depth
            assert total<=2*t+4
            assert sum(Fraction(1,2**(j+1)) for j in range(depth))==1-Fraction(1,2**depth)
    for shell,level in product(range(12),range(15)):
        assert 4**shell>=shell+1
        for delta in [Decimal('0.4'),Decimal('0.01'),Decimal('1e-20')]:
            t=(1+shell-delta.ln()).sqrt()
            A,H=Decimal(512),Decimal(24)
            rate=2+(4*A).ln()+H*Decimal(2).ln()
            log_union=A.ln()+H*level*Decimal(2).ln()-rate*(t+level+1)**2
            assert log_union<=delta.ln()-(shell+level+2)*Decimal(2).ln()


def main():
    with localcontext() as context:
        context.prec=80
        chain_checks()
        geometry=geometry_checks()
        scalar=scalar_checks()
        continuous,ratios=continuous_checks()
        finite,products=finite_likelihood_checks()
    result={'status':'passed','geometry_cases':geometry,'scalar_cases':scalar,
            'continuous_three_ray_models':continuous,'exact_finite_MLE_events':finite,
            'product_affinity_identities':products,'local_information_ratios':ratios,
            'arithmetic':'exact rational squared-norm and finite-probability checks; 80-digit Decimal exp/log/sqrt',
            'chain_budget_and_tail_allocation':'passed'}
    OUT.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='local_information_ratios'},indent=2))

if __name__=='__main__':main()
