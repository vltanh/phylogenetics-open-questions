#!/usr/bin/env python3
"""Independent exact multinomial checks; no imports from the Lean draft.

These finite checks supplement the uniform proofs. They do not establish
novelty, Lean compilation, or general correctness by themselves.
"""
from fractions import Fraction as F
from math import comb
from decimal import Decimal, localcontext
import json


def quartet_laws(r):
    e = F(1, 2**r)
    p = (F(2, 3)-e/3, F(1, 6)+5*e/12, F(1, 6)-e/12)
    return e, p, (p[0], p[2], p[1])


def exact_risk(p, q, m):
    risk = F(0)
    decoder_risk = F(0)
    normalization = F(0)
    cells = 0
    for n0 in range(m+1):
        for n1 in range(m-n0+1):
            n2 = m-n0-n1
            mult = comb(m, n0)*comb(m-n0, n1)
            pp = p[0]**n0*p[1]**n1*p[2]**n2
            qq = q[0]**n0*q[1]**n1*q[2]**n2
            risk += mult*min(pp, qq)/2
            test = F(1) if n1 > n2 else F(0) if n2 > n1 else F(1,2)
            decoder_risk += mult*(pp*(1-test)+qq*test)/2
            normalization += mult*pp
            cells += 1
    assert normalization == 1
    assert decoder_risk == risk
    return risk, cells


def D(x):
    return Decimal(x.numerator)/Decimal(x.denominator)


def main():
    checks = cells = 0
    samples = []
    with localcontext() as ctx:
        ctx.prec = 90
        tol = Decimal("1e-75")
        for r in range(1, 9):
            e, p, q = quartet_laws(r)
            assert sum(p) == sum(q) == 1 and min(p) >= F(1,8)
            assert p[1]-p[2] == e/2
            rho = sum((D(a)*D(b)).sqrt() for a,b in zip(p,q))
            assert D(1-e*e/2)-tol <= rho <= D(1-e*e/6)+tol
            # Literal source weights sum exactly to one; only source A differs.
            weights = [e]+[F(2**i,2**r) for i in range(r)]
            assert sum(weights) == 1 and weights[0] == weights[1] == e
            for m in (0,1,2,3,5,8,13,21,34,55):
                risk, count = exact_risk(p,q,m)
                cells += count
                checks += 1
                rr = D(risk)
                assert rho**(2*m)/4-tol <= rr <= rho**m/2+tol
                assert D((1-m*e*e)/4)-tol <= rr
                assert rr <= D((1-e*e/6)**m/2)+tol
                if risk <= F(1,8):
                    assert m >= 2**(2*r-1)
                dt_risk = (1-e)**m/2
                assert dt_risk >= (1-m*e)/2
                if dt_risk <= F(1,4):
                    assert m >= 2**(r-1)
                if r <= 3 and m in (1,13,55):
                    samples.append({"r":r,"loci":m,"optimal_quartet_error":float(risk),
                                    "optimal_displayed_tree_error":float(dt_risk)})
    print(json.dumps({"exact_multinomial_experiments":checks,
                      "count_cells_checked":cells,"examples":samples,
                      "Lean_compilation":"not performed"},indent=2))


if __name__ == "__main__":
    main()
