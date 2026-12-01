#!/usr/bin/env python3
"""Independent first-coalescence and phase checks. Does not import the project.

The numerical calculation integrates piecewise hazard densities; a separate
closed-form calculation is compared with it. Finite algebra is checked over Q.
These checks are supporting evidence, not Lean compilation or a theorem proof.
"""
from fractions import Fraction as Q
from itertools import product
import json
import math
import random
from scipy.integrate import quad
import sympy as sp


def hazard_transform(schedule, root_start, root_rate, decay):
    survival, total = 1.0, 0.0
    for start, stop, rate in schedule:
        term, err = quad(lambda t: math.exp(-decay*t) * rate *
                         math.exp(-rate*(t-start)), start, stop,
                         epsabs=1e-14, epsrel=1e-12)
        total += survival * term
        survival *= math.exp(-rate*(stop-start))
    tail, err = quad(lambda z: math.exp(-decay*(root_start+z)) *
                     root_rate * math.exp(-root_rate*z), 0, math.inf,
                     epsabs=1e-14, epsrel=1e-12)
    return total + survival * tail


def segment(start, duration, rate, decay, tail):
    return (math.exp(-decay*start) * rate/(rate+decay) *
            (-math.expm1(-(rate+decay)*duration)) +
            math.exp(-rate*duration)*tail)


def closed(ages, rates, decay):
    tau, H, U, R = ages
    kb, kd, kn, ks, k0 = rates
    O = math.exp(-decay*R)*k0/(k0+decay)
    C = segment(U, R-U, ks, decay, O)
    D = segment(H, U-H, kd, decay, C)
    N = segment(H, R-H, kn, decay, O)
    B = segment(tau, H-tau, kb, decay, 0)
    v = math.exp(-kb*(H-tau))
    return B, v, D, N, C, O


def main():
    rng = random.Random(20261129)
    max_error = 0.0
    pair_checks = 0
    for case in range(36):
        gaps = [rng.uniform(.15, 1.8) for _ in range(4)]
        ages = tuple(sum(gaps[:i+1]) for i in range(4))
        rates = tuple(10**rng.uniform(-3, 1) for _ in range(5))
        decay = 10**rng.uniform(-.7, .5)
        tau, H, U, R = ages
        kb, kd, kn, ks, k0 = rates
        B, v, D, N, C, O = closed(ages, rates, decay)
        first = [(tau, H, kb)]
        branch_D = hazard_transform(first+[(H,U,kd),(U,R,ks)], R,k0,decay)
        branch_N = hazard_transform(first+[(H,R,kn)], R,k0,decay)
        branch_split = hazard_transform(first+[(H,R,0)], R,k0,decay)
        cross_D = hazard_transform([(U,R,ks)], R,k0,decay)
        cross_N = hazard_transform([], R,k0,decay)
        for q, alpha in product([.05,.3,.5,.8,.95], [0,.25,.9,1]):
            weights = (q*q+alpha*q*(1-q), (1-q)**2+alpha*q*(1-q),
                       2*(1-alpha)*q*(1-q))
            direct_ab = sum(w*t for w,t in zip(weights,
                            [branch_D,branch_N,branch_split]))
            direct_ac = q*cross_D+(1-q)*cross_N
            closed_ab = B+v*sum(w*t for w,t in zip(weights,[D,N,O]))
            closed_ac = q*C+(1-q)*O
            E0, E1, K = B+v*N-O, B+v*D-C, v*(D+N-2*O)
            contrast = (1-q)*E0+q*E1-(1-alpha)*K*q*(1-q)
            err = max(abs(direct_ab-closed_ab), abs(direct_ac-closed_ac),
                      abs((direct_ab-direct_ac)-contrast))
            max_error=max(max_error,err)
            assert err < 2e-12
            assert E0>0 and E1>0 and K>0
            pair_checks += 1

    phase_checks=0
    for E0,E1,c in product([Q(1,100),Q(1,10),Q(1,2),Q(1)],
                          [Q(1,100),Q(1,10),Q(1,2),Q(1)],
                          [Q(0),Q(1,20),Q(1,2),Q(1),Q(2),Q(5)]):
        polynomial=lambda q:(1-q)*E0+q*E1-c*q*(1-q)
        if c>0:
            vertex=(c+E0-E1)/(2*c)
            minimum=min(polynomial(Q(0)),polynomial(Q(1)),
                        polynomial(vertex) if 0<=vertex<=1 else max(E0,E1))
        else: minimum=min(E0,E1)
        criterion=c>E0+E1 and (c-E0-E1)**2>4*E0*E1
        assert (minimum<0)==criterion
        phase_checks+=1

    B,v,D,N,C,O,q,alpha=sp.symbols('B v D N C O q alpha')
    exact_ab=B+v*((q*q+alpha*q*(1-q))*D+
                 ((1-q)**2+alpha*q*(1-q))*N+2*(1-alpha)*q*(1-q)*O)
    exact_ac=q*C+(1-q)*O
    E0,E1,K=B+v*N-O,B+v*D-C,v*(D+N-2*O)
    assert sp.expand(exact_ab-exact_ac-((1-q)*E0+q*E1-
                     (1-alpha)*K*q*(1-q)))==0

    B,v,D,N,C,O=closed((1,2,3,4),(1e-4,1e-4,1e-4,1,1),1)
    E0,E1,K=B+v*N-O,B+v*D-C,v*(D+N-2*O)
    c=K/2
    disc=(c-E0-E1)**2-4*E0*E1
    lo=(c+E0-E1-math.sqrt(disc))/(2*c)
    hi=(c+E0-E1+math.sqrt(disc))/(2*c)
    result={"pair_hazard_quadrature_comparisons":pair_checks,
            "maximum_absolute_error":max_error,
            "exact_rational_phase_cases":phase_checks,
            "symbolic_contrast_identity":True,
            "finite_example":{"ages":[1,2,3,4],"decay":1,
              "rates":[1e-4,1e-4,1e-4,1,1],"correlation":.5,
              "anomaly_interval":[lo,hi],"interval_length":hi-lo},
            "lean_compilation":"not run"}
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
