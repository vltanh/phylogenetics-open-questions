#!/usr/bin/env python3
"""Explicit inverse for exact population count moments.

Inputs are rational numbers (integers or strings such as "3/7"). This is
a reference inverse, not a noise-fitting procedure. An empirical input
usually needs a separate constrained projection before it is model-valid.
"""
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
from math import isqrt
import json
from pathlib import Path


def F(x):
    return Fraction(str(x))


def D(x):
    if isinstance(x, Decimal):
        return x
    x = F(x)
    return Decimal(x.numerator) / Decimal(x.denominator)


def fraction_sqrt(x):
    if x < 0:
        raise ValueError("negative discriminant")
    a, b = isqrt(x.numerator), isqrt(x.denominator)
    return Fraction(a, b) if a*a == x.numerator and b*b == x.denominator else None


def coordinate(M, a, beta, c, p, d):
    """Concrete moment map; used to validate, not to derive, the inverse."""
    h = beta-c
    v1, v0 = h*p+d*(1-p), h*p-d*p
    v = a*v1+(M-a)*v0
    return v+M*c*p, M*c*c*p-h*v, M*c*c*p*p-a*v1*v1-(M-a)*v0*v0


def recover(data, precision=70):
    with localcontext() as ctx:
        ctx.prec = precision
        M, beta, c = (F(data[k]) for k in ("M", "beta", "c"))
        if M <= 0 or M.denominator != 1 or beta <= 0 or c <= 0:
            raise ValueError("require positive integer M and beta,c > 0")
        mean = list(map(F, data["means"]))
        cross = list(map(F, data["cross_length"]))
        second = list(map(F, data["factorial_variance"]))
        if not mean or len(mean) != len(cross) or len(mean) != len(second):
            raise ValueError("three arrays must have the same positive length")
        h = beta-c
        pi = [(k+h*u)/(M*beta*c) for u,k in zip(mean,cross)]
        if any(p < 0 or p > 1 for p in pi) or sum(pi) != 1:
            raise ValueError("moments imply a reset vector outside the probability simplex")
        delta = [u-M*beta*p for u,p in zip(mean,pi)]
        knn = M*(c*c-h*h)
        S = [-v+2*p*k-p*p*knn for p,k,v in zip(pi,cross,second)]
        interior = [i for i,p in enumerate(pi) if 0 < p < 1]
        tol = Decimal(10) ** (-(precision//2))
        result = {"reset_probabilities": list(map(str,pi)), "M": str(M)}
        if interior:
            i = interior[0]
            A, B = M*pi[i]*(1-pi[i]), (1-2*pi[i])*delta[i]
            if S[i] <= 0:
                raise ValueError("interior reset probability requires positive contrast square")
            discriminant = B*B+4*A*S[i]
            sq = fraction_sqrt(discriminant)
            if sq is not None:
                d = (sq-B)/(2*A)
            else:
                sqd = D(discriminant).sqrt()
                d = 2*D(S[i])/(sqd+D(B)) if B >= 0 else (sqd-D(B))/(2*D(A))
            result["inverse_coordinate"] = i
            result["quadratic"] = {"A":str(A),"B":str(B),"S":str(S[i])}
        else:
            outside = [i for i,p in enumerate(pi) if p == 0 and mean[i] > 0]
            if not outside:
                roots = [M*p for p in pi]
                for i in range(len(pi)):
                    if coordinate(M,roots[i],beta,c,pi[i],Fraction(1)) != (mean[i],cross[i],second[i]):
                        raise ValueError("moments do not equal the silent model's moments")
                return result | {"status":"unidentified_rate", "ancestral_counts":list(map(str,roots)),
                                 "attenuation":None, "reason":"point-mass reset and matching monochromatic ancestor"}
            i = outside[0]
            if delta[i] <= 0 or S[i] <= 0:
                raise ValueError("informative boundary needs positive mean and contrast square")
            d = S[i]/delta[i]
            result["inverse_coordinate"] = i
        dd = D(d)
        if dd <= 0:
            raise ValueError("nonpositive attenuation")
        roots = [D(M*p)+D(v)/dd for p,v in zip(pi,delta)]
        integers = [int(v.to_integral_value()) for v in roots]
        if any(v < -tol or v > D(M)+tol or abs(v-Decimal(n)) > tol for v,n in zip(roots,integers)):
            raise ValueError("moments imply noninteger or out-of-range ancestral counts")
        if sum(integers) != M:
            raise ValueError("ancestral counts do not sum to M")
        residual = Decimal(0)
        for i,p in enumerate(pi):
            prediction = coordinate(D(M),Decimal(integers[i]),D(beta),D(c),D(p),dd)
            for expected, actual in zip(prediction,(mean[i],cross[i],second[i])):
                residual = max(residual, abs(expected-D(actual)))
        if residual > tol:
            raise ValueError("input moments fail the full reconstructed moment map")
        result |= {"status":"identified", "ancestral_counts":integers,
                   "attenuation":str(d), "max_moment_residual":str(residual)}
        if "mu_t" in data:
            nu_t = -dd.ln()-D(data["mu_t"])
            if nu_t < -tol:
                raise ValueError("attenuation implies a negative scaled substitution rate")
            result["nu_t"] = str(nu_t)
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON with M,beta,c and three moment arrays")
    parser.add_argument("--precision", type=int, default=70)
    args = parser.parse_args()
    try:
        answer = recover(json.loads(args.input.read_text()), args.precision)
    except (ValueError, KeyError, ArithmeticError) as exc:
        parser.exit(2, f"invalid exact-moment input: {exc}\n")
    print(json.dumps(answer,indent=2))


if __name__ == "__main__":
    main()
