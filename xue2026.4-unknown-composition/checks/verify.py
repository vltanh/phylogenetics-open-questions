#!/usr/bin/env python3
"""Independent symbolic PGF identities and exact inverse/boundary checks."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import sympy as sp
from recover import coordinate, recover


def symbolic_pgf():
    M,a,beta,c,p,d,s,w=sp.symbols("M a beta c p d s w")
    h=beta-c
    root_one=h*p+d*(1-p)
    root_zero=h*p-d*p
    logpgf=a*sp.log(1+h*s+root_one*w)+(M-a)*sp.log(1+h*s+root_zero*w)-M*sp.log(1-c*s-c*p*w)
    at=lambda f:sp.simplify(f.subs({s:0,w:0}))
    u=at(sp.diff(logpgf,w)); kn=at(sp.diff(logpgf,w,s))
    k2=at(sp.diff(logpgf,w,2)); knn=at(sp.diff(logpgf,s,2))
    S=-k2+2*p*kn-p*p*knn
    identities=[
        u-(M*beta*p+d*(a-M*p)),
        kn+h*u-M*beta*c*p,
        S-d*d*(a*(1-p)**2+(M-a)*p*p),
        S-M*p*(1-p)*d*d-(1-2*p)*(u-M*beta*p)*d,
    ]
    lam,mu,nu,r,z=sp.symbols("lambda mu nu r z")
    f=(1+(beta-c)*(r-1)+d*(z-r))/(1-c*(r-1))
    meanf=(1+(beta-c)*(r-1))/(1-c*(r-1))
    derivative=sp.diff(f,beta)*(lam-mu)*beta+sp.diff(f,c)*lam*beta-sp.diff(f,d)*(mu+nu)*d
    identities.append(derivative-mu*(1-f)-nu*(meanf-f)-lam*f*(meanf-1))
    for identity in identities:
        assert sp.factor(identity)==0
    # The two physical positive-insertion examples differ in second moments.
    first=coordinate(F(1),F(0),F(1,2),F(1,2),F(1,2),F(1,8))
    other=coordinate(F(1),F(0),F(1,2),F(1,2),F(3,7),F(1,16))
    assert first[0]==other[0] and first[1]!=other[1]
    return len(identities)


def exact_binary():
    count=0
    for M in range(1,7):
        for a,p,beta,c,d in product(range(M+1),[F(0),F(1,7),F(1,2),F(2,3),F(1)],
                                   [F(1,2),F(1),F(2)],[F(1,2),F(2,3)], [F(1,8),F(1,7)]):
            row=[coordinate(F(M),F(a),beta,c,p,d),coordinate(F(M),F(M-a),beta,c,1-p,d)]
            data={"M":M,"beta":str(beta),"c":str(c),
                  "means":[str(r[0]) for r in row],"cross_length":[str(r[1]) for r in row],
                  "factorial_variance":[str(r[2]) for r in row]}
            got=recover(data)
            assert list(map(F,got["reset_probabilities"]))==[p,1-p]
            if (p==0 and a==0) or (p==1 and a==M):
                assert got["status"]=="unidentified_rate"
            else:
                assert got["status"]=="identified"
                assert F(got["attenuation"])==d
                assert got["ancestral_counts"]==[a,M-a]
            count+=1
    return count


def alphabets_and_boundaries():
    profiles=[([F(1)],[4]),([F(1),F(0)],[0,4]),
              ([F(1,2),F(1,3),F(1,6)],[2,0,3]),
              ([F(0),F(1,3),F(2,3)],[3,1,0]),
              ([F(1,10),F(2,10),F(3,10),F(4,10)],[1,2,0,1])]
    for pi,roots in profiles:
        M=sum(roots); beta,c,d=F(1),F(2,3),F(1,7)
        row=[coordinate(F(M),F(a),beta,c,p,d) for a,p in zip(roots,pi)]
        data={"M":M,"beta":str(beta),"c":str(c),
              "means":[str(r[0]) for r in row],"cross_length":[str(r[1]) for r in row],
              "factorial_variance":[str(r[2]) for r in row]}
        got=recover(data)
        assert list(map(F,got["reset_probabilities"]))==pi
        assert list(map(F,got["ancestral_counts"]))==roots
    # Exact rational evaluations of the entire no-insertion PGF collision.
    for M,beta,s,w in product(range(7),[F(1,3),F(1,2),F(2)],[F(-1,7),F(1,9)],[F(-1,8),F(1,11)]):
        f=lambda p,d:(1+beta*s+(beta*p-d*p)*w)**M
        assert f(F(1,2),beta/2)==f(F(1,3),beta/4)
    # Reject states excluded by the theorem and inconsistent exact moments.
    example=json.loads((Path(__file__).parent/"example.json").read_text())
    assert recover(example)["ancestral_counts"]==[1,3,1]
    invalid=[example|{"M":0},example|{"c":0},example|{"means":[0,0,0]},
             example|{"factorial_variance":[0,0,0]}]
    for data in invalid:
        try: recover(data)
        except ValueError: pass
        else: raise AssertionError("invalid exact-moment data accepted")
    return len(profiles),7*3*2*2,len(invalid)


def main():
    symbolic=symbolic_pgf()
    binary=exact_binary()
    alphabet,pgf,bad=alphabets_and_boundaries()
    print(f"Passed {symbolic} symbolic PGF/ODE identities; {binary} exact binary inverse cases; "
          f"{alphabet} alphabet/boundary profiles; {pgf} full-PGF collision evaluations; "
          f"{bad} invalid-input checks.")


if __name__=="__main__":
    main()
