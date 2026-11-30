#!/usr/bin/env python3
"""Exact regular JC quartet fibre enumeration. Requires SymPy 1.14.

Input is JSON with either `parameters` (p,a1,a2,a3,a4,e,b1,b2,b3,b4,f)
or `observations` containing M (3x3), X, Y, Z. Use rational strings.
The program reports exact algebraic expressions; no numerical fit is used.
"""
from __future__ import annotations
import argparse
import itertools
import json
from pathlib import Path
import sympy as sp

T = sp.Symbol("t")
NAMES = "p a1 a2 a3 a4 e b1 b2 b3 b4 f".split()


def rational(value):
    if isinstance(value, float):
        raise ValueError("Use rational strings, not JSON floating-point values")
    return sp.Rational(value)


def observe(values):
    p,a,b,c,d,e,f,g,h,i,j = values
    u=sp.Matrix([a,b,a*b]); v=sp.Matrix([c,d,c*d])
    w=sp.Matrix([f,g,f*g]); z=sp.Matrix([h,i,h*i])
    return (p*e*u*v.T+(1-p)*j*w*z.T,
            p*a*b+(1-p)*f*g, p*c*d+(1-p)*h*i,
            p*a*b*c*d+(1-p)*f*g*h*i)


def exact_sign(value):
    """Sign of a real algebraic expression, with an isolating-root fallback."""
    value = sp.simplify(value)
    if value == 0:
        return 0
    if value.is_positive is True:
        return 1
    if value.is_negative is True:
        return -1
    x=sp.Dummy("x")
    poly=sp.Poly(sp.minimal_polynomial(value,x),x)
    for root in poly.real_roots(radicals=False):
        if poly.same_root(root,value):
            if root.is_zero is True:
                return 0
            if root.is_positive is True:
                return 1
            if root.is_negative is True:
                return -1
    raise ArithmeticError("SymPy did not certify an algebraic sign; no guess was made")


def build_chart(data):
    M,X,Y,Z=data
    delta=M[0,0]*M[1,1]-M[0,1]*M[1,0]
    covariance=Z-X*Y
    if delta==0 or covariance==0:
        raise ValueError("Outside the proved regular stratum: Delta or covariance is zero")
    ell=M[:,0].cross(M[:,1])/delta
    if any(sp.simplify(v)!=0 for v in (ell.T*M)):
        raise ValueError("The observable matrix is not rank two")
    A=-ell[0]*T-ell[1]
    d=[M[0,k]-T*M[1,k] for k in range(3)]
    F=sp.Poly((X*T-A*A)*d[2]**2+(Y*A*A-Z*T)*d[0]*d[1],T)
    if F.is_zero:
        raise ValueError("Outside the proved regular stratum: the quartic is identically zero")
    if F.degree()>4:
        raise AssertionError("Quartic degree implementation error")
    return A,d,F


def decode(data,A,d,t,u):
    _,X,_,_=data
    A_t=A.subs(T,t); A_u=A.subs(T,u)
    dt=[x.subs(T,t) for x in d]; du=[x.subs(T,u) for x in d]
    denominators=[t,u,t-u,A_t,A_u,*dt,*du]
    if any(exact_sign(x)==0 for x in denominators):
        return None
    Lt=A_t**2/t; Lu=A_u**2/u
    if exact_sign(Lt-Lu)==0:
        return None
    p=sp.simplify((X-Lu)/(Lt-Lu))
    if exact_sign(p)==0 or exact_sign(1-p)==0:
        return None
    values=[p,A_t,A_t/t,du[2]/du[1],du[2]/du[0],
            du[0]*du[1]/(du[2]*(t-u)*(A_t/t)*p),
            A_u,A_u/u,dt[2]/dt[1],dt[2]/dt[0],
            dt[0]*dt[1]/(dt[2]*(u-t)*(A_u/u)*(1-p))]
    return [sp.simplify(x) for x in values]


def enumerate_fibre(data):
    A,d,F=build_chart(data)
    # Unique roots, so multiple roots are not counted more than once.
    roots=list(dict.fromkeys(F.real_roots()))
    candidates=[]
    for i,j in itertools.combinations(range(len(roots)),2):
        values=decode(data,A,d,roots[i],roots[j])
        if values is None:
            continue
        biological=(exact_sign(values[0])>0 and exact_sign(1-values[0])>0
                    and all(exact_sign(x)>0 and exact_sign(1-x)>=0 for x in values[1:]))
        candidates.append({"root_indices":[i,j],"biological":biological,"values":values})
    return F,roots,candidates


def serialize(data):
    F,roots,candidates=enumerate_fibre(data)
    return {"status":"exact regular-stratum result",
            "quartic":str(sp.factor(F.as_expr())),
            "real_roots":[str(r) for r in roots],
            "biological_ordered_count":2*sum(c["biological"] for c in candidates),
            "candidates":[{"root_indices":c["root_indices"],
                           "biological":c["biological"],
                           "parameters":dict(zip(NAMES,map(str,c["values"])))}
                          for c in candidates],
            "note":"Each unordered candidate also has its class-swapped representation."}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    payload=json.loads(args.input.read_text())
    if "parameters" in payload:
        data=observe(list(map(rational,payload["parameters"])))
    else:
        obs=payload["observations"]
        data=(sp.Matrix([[rational(x) for x in row] for row in obs["M"]]),
              rational(obs["X"]),rational(obs["Y"]),rational(obs["Z"]))
    result=json.dumps(serialize(data),indent=2)+"\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result,end="")


if __name__=="__main__":
    main()
