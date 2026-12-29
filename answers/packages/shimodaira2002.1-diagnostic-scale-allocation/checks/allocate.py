#!/usr/bin/env python3
"""Exact two-parameter local design, with a separately labelled numerical AU adapter.

The exact core accepts rational rank-one per-replicate information matrices and
costs. All reported certificates are checked symbolically. No Monte Carlo or
statistical-coverage guarantee is inferred from a nominal design certificate.
Requires sympy; the optional AU adapter also uses mpmath (a sympy dependency).
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import sympy as sp
import mpmath as mp


def rational(x):
    return sp.Rational(str(x))


def sign(x):
    """Decide an algebraic sign, or fail instead of treating numerics as proof."""
    x = sp.cancel(x)
    if x == 0 or x.is_zero is True:
        return 0
    if x.is_positive is True:
        return 1
    if x.is_negative is True:
        return -1
    y = sp.simplify(x)
    if y == 0 or y.is_zero is True:
        return 0
    if y.is_positive is True:
        return 1
    if y.is_negative is True:
        return -1
    z = sp.polys.numberfields.to_number_field(y).to_root(radicals=False)
    if z.is_positive is True:
        return 1
    if z.is_negative is True:
        return -1
    if z.is_zero is True:
        return 0
    raise ArithmeticError(f"Algebraic comparison not decided: {x}")


def add(M, N):
    return tuple(a+b for a,b in zip(M,N))


def scale(t, M):
    return tuple(t*a for a in M)


def determinant(M):
    A,B,D=M
    return sp.cancel(A*D-B*B)


def value(M):
    A,B,D=M
    return sp.cancel((A+D+2*B)/determinant(M))


def solution(M):
    A,B,D=M
    det=determinant(M)
    return ((D+B)/det,-(A+B)/det)


def quadratic(M,z):
    A,B,D=M
    x,y=z
    return sp.cancel(A*x*x+2*B*x*y+D*y*y)


def information(base,H,weights):
    M=tuple(base)
    for Hi,wi in zip(H,weights):
        M=add(M,scale(wi,Hi))
    return M


def certificate(base,H,weights,budget):
    """Global supporting-hyperplane certificate, valid for every feasible design."""
    M=information(base,H,weights)
    z=solution(M)
    g=[quadratic(Hi,z) for Hi in H]
    lam=g[0]
    for gi in g[1:]:
        if sign(gi-lam)>0:
            lam=gi
    V=value(M)
    lower=sp.cancel(2*V-quadratic(base,z)-budget*lam)
    feasible=all(sign(w)>=0 for w in weights) and sign(sum(weights)-budget)==0
    active_equal=all(sign(gi-lam)==0 for gi,w in zip(g,weights) if sign(w)>0)
    return {"optimal":feasible and active_equal,
            "value":V,"lower_bound":lower,"gap":sp.cancel(V-lower),
            "lambda":lam,"scores":g,"solution":z}


def solve_exact(base,H,budget):
    """Enumerate O(m^2) pairs, with exact algebraic root/comparison operations."""
    base=tuple(map(rational,base))
    H=[tuple(map(rational,Hi)) for Hi in H]
    C=rational(budget)
    if not H or C<0:
        raise ValueError("A nonempty scale grid and nonnegative budget are required.")
    if base[0]<=0 or determinant(base)<=0:
        raise ValueError("Protected baseline information must be positive definite.")
    for Hi in H:
        if Hi[0]<0 or Hi[2]<0 or determinant(Hi)!=0 or Hi==(0,0,0):
            raise ValueError("Each candidate must be a nonzero PSD rank-one matrix.")
    if C==0:
        weights=[sp.S.Zero]*len(H)
        # Every zero-budget design is the same baseline; no support bound is needed.
        return weights,{"optimal":True,"value":value(base),"lower_bound":value(base),
                        "gap":sp.S.Zero,"lambda":sp.S.Zero,"scores":[],"solution":solution(base)}
    t=sp.Symbol("t",real=True)
    best=None
    best_weights=None
    for i in range(len(H)):
        for j in range(i,len(H)):
            P=add(base,scale(C,H[j]))
            D=tuple(a-b for a,b in zip(H[i],H[j]))
            n0=P[0]+P[2]+2*P[1]
            n1=D[0]+D[2]+2*D[1]
            q0=determinant(P)
            q1=D[0]*P[2]+P[0]*D[2]-2*P[1]*D[1]
            q2=determinant(D)
            poly=sp.Poly(n1*q0-n0*q1-2*n0*q2*t-n1*q2*t*t,t)
            candidates=[sp.S.Zero,C]
            if not poly.is_zero:
                for r in sp.polys.polytools.real_roots(poly):
                    if sign(r)>0 and sign(C-r)>0:
                        candidates.append(r)
            for r in candidates:
                w=[sp.S.Zero]*len(H)
                w[i]+=r
                w[j]+=C-r
                V=value(information(base,H,w))
                if best is None or sign(V-best)<0:
                    best=V
                    best_weights=w
    cert=certificate(base,H,best_weights,C)
    if not cert["optimal"] or sign(cert["gap"])!=0:
        raise AssertionError("Candidate failed the independent global certificate.")
    return best_weights,cert


def round_pair(base,H,costs,weights,budget):
    C=rational(budget)
    costs=list(map(rational,costs))
    active=[i for i,w in enumerate(weights) if sign(w)>0]
    total_cost=sum(costs[i] for i in active)
    counts=[0]*len(H)
    if C>total_cost and active:
        theta=sp.cancel(1-total_cost/C)
        for i in active:
            counts[i]=int(sp.ceiling(theta*weights[i]/costs[i]))
        bound=1/theta
        mode="shrink_then_ceil"
    else:
        theta=None
        bound=None
        for i in active:
            counts[i]=int(sp.floor(weights[i]/costs[i]))
        mode="floor_small_budget"
    spent=sum(costs[i]*counts[i] for i in range(len(H)))
    if spent>C:
        raise AssertionError("Rounding exceeded the authorized extra budget.")
    V=value(information(base,H,[costs[i]*counts[i] for i in range(len(H))]))
    Vopt=value(information(base,H,weights))
    ratio=sp.cancel(V/Vopt)
    if bound is not None and sign(ratio-bound)>0:
        raise AssertionError("Rounding failed the proved variance bound.")
    return {"extra_counts":counts,"spent":spent,"unused":C-spent,
            "mode":mode,"theta":theta,"uniform_factor":bound,
            "actual_ratio_to_continuous_optimum":ratio,"value":V}


def prepare(data):
    costs=list(map(rational,data["costs"]))
    protected_raw=list(map(rational,data.get("protected",[0]*len(costs))))
    if any(b.q!=1 for b in protected_raw):
        raise ValueError("Protected counts must be integers; fractional counts are not truncated.")
    protected=list(map(int,protected_raw))
    if len(protected)!=len(costs) or any(b<0 for b in protected) or any(a<=0 for a in costs):
        raise ValueError("Positive costs and nonnegative integral protected counts are required.")
    adapter=None
    if data.get("mode","information")=="au":
        precision=rational(data.get("precision",24))
        if precision.q!=1:
            raise ValueError("Adapter precision must be an integer.")
        prec=int(precision)
        if not 10<=prec<=100:
            raise ValueError("Adapter precision must lie between 10 and 100 decimal digits.")
        with mp.workdps(prec+20):
            d=mp.mpf(str(data["pilot"]["d"]))
            c=mp.mpf(str(data["pilot"]["c"]))
            per=[]
            scales=list(map(rational,data["scales"]))
            if any(r<=0 for r in scales):
                raise ValueError("All relative sample sizes must be strictly positive.")
            for r in scales:
                rr=mp.mpf(str(sp.N(r,prec+10)))
                z=d*mp.sqrt(rr)+c/mp.sqrt(rr)
                p=mp.erfc(z/mp.sqrt(2))/2
                tail=mp.erfc(-z/mp.sqrt(2))/2
                phi=mp.exp(-z*z/2)/mp.sqrt(2*mp.pi)
                q=rational(mp.nstr(phi*phi/(p*tail),prec))
                per.append((q*r,q,q/r))
            adapter={"status":"numerical nominal Fisher adapter; no interval error certificate",
                     "coefficient_decimal_digits":prec,
                     "au_delta_variance_factor":mp.nstr(mp.exp(-(d-c)**2)/(2*mp.pi),prec)}
    else:
        per=[tuple(map(rational,row)) for row in data["information"]]
    if len(per)!=len(costs) or any(len(row)!=3 for row in per):
        raise ValueError("One [A,B,D] information triple per scale and cost is required.")
    base=tuple(map(rational,data.get("baseline",[0,0,0])))
    for bi,Fi in zip(protected,per):
        base=add(base,scale(bi,Fi))
    H=[scale(1/ai,Fi) for ai,Fi in zip(costs,per)]
    return base,H,costs,protected,adapter


def encode(obj):
    if isinstance(obj,dict):
        return {k:encode(v) for k,v in obj.items()}
    if isinstance(obj,(list,tuple)):
        return [encode(v) for v in obj]
    if isinstance(obj,sp.Basic):
        return {"exact":str(obj),"decimal":str(sp.N(obj,16))}
    return obj


def run(data):
    base,H,costs,protected,adapter=prepare(data)
    weights,cert=solve_exact(base,H,data["budget"])
    rounded=round_pair(base,H,costs,weights,data["budget"])
    return {"status":"exact certificate for the supplied rational information",
            "numerical_adapter":adapter,"protected_counts":protected,
            "extra_cost_weights":weights,"certificate":cert,
            "rounded":rounded,
            "total_counts":[a+b for a,b in zip(protected,rounded["extra_counts"])],
            "scope":"Local two-parameter asymptotic Monte Carlo variance. Does not certify AU coverage, scaling-law adequacy, pilot accuracy, or a globally optimal integer allocation."}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path)
    p.add_argument("--output",type=Path)
    args=p.parse_args()
    result=json.dumps(encode(run(json.loads(args.input.read_text()))),indent=2)+"\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result,end="")
