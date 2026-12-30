#!/usr/bin/env python3
"""Exact inverse on the positive five-taxon equal-cherry strata.

Input JSON gives ten complement-pooled informative pair weights in the order
12,13,14,15,23,24,25,34,35,45. Rational strings are accepted and weights are
normalized internally. The inverse assumes exact model observations.
Fidelity squares are exact. The displayed square roots are numerical conveniences.

For a singular observation, the output gives the complete open parameter
interval, with exact rational endpoints, and a feasible point. Affine inequalities determine the interval.
Use --parameter to evaluate a proposed point and --clock to restrict the inverse
to positive binary clocks with a root inside an edge.
"""
from __future__ import annotations
import argparse
from fractions import Fraction as Q
import json
import math
from pathlib import Path

PAIRS = ("12","13","14","15","23","24","25","34","35","45")
PAIR_FLIP = (9,7,2,5,8,3,6,1,4,0)
FIBER_FORMULAS = {
    "Y":"(eta+rho*z)/sigma",
    "x":"(z-1)/(z+1)", "y":"(Y-1)/(Y+1)", "A":"(z-sigma)/(z+1)",
    "Bd":"(z*Y-tau+delta*z-kappa)/((z+1)*(Y+1))",
    "Be":"(z*Y-tau-delta*z+kappa)/((z+1)*(Y+1))",
    "Cd":"(Y-rho+delta)/(Y+1)", "Ce":"(Y-rho-delta)/(Y+1)",
}
FEASIBILITY = ["z > 1","Y > 1","A > 0","Bd > 0","Be > 0","Cd > 0","Ce > 0",
               "Bd*Ce = Be*Cd","A*Cd < Bd","A*Bd < x*Cd","Bd*Ce < y*A",
               "y*Cd < Ce","y*Ce < Cd"]
FACE_NAMES = ("z > 1", "Y > 1", "A > 0", "Cd > 0", "Ce > 0",
              "c^2 < 1", "u^2 < 1", "v^2 < 1", "d^2 < 1", "e^2 < 1")

def _strings(values):
    return {k:str(v) for k,v in values.items()}

def _chart(r,z):
    w = (r["eta"]+r["rho"]*z)/r["sigma"]
    if z == -1 or w == -1:
        raise ValueError("the proposed parameter is a pole of the coordinate chart")
    return w, {
        "x":(z-1)/(z+1), "y":(w-1)/(w+1), "A":(z-r["sigma"])/(z+1),
        "Bd":(z*w-r["tau"]+r["delta"]*z-r["kappa"])/((z+1)*(w+1)),
        "Be":(z*w-r["tau"]-r["delta"]*z+r["kappa"])/((z+1)*(w+1)),
        "Cd":(w-r["rho"]+r["delta"])/(w+1),
        "Ce":(w-r["rho"]-r["delta"])/(w+1),
    }

def _domain(q):
    x,y,A,B,E,C,F = (q[k] for k in ("x","y","A","Bd","Be","Cd","Ce"))
    return (0 < x < 1 and 0 < y < 1 and min(A,B,E,C,F) > 0 and B*F == E*C
            and A*C < B and A*B < x*C and B*F < y*A and y*C < F and y*F < C)

def _affine_faces(r,z):
    """The ten faces formalized in FilteredBinary.Single.affineFaces."""
    R,S,T,H,D,K = (r[k] for k in ("rho","sigma","tau","eta","delta","kappa"))
    w = (H+R*z)/S
    return (z-1,w-1,z-S,w-R+D,w-R-D,
            R*z+S*w-R*S-T-K+S*D,
            (T+H+K+S*D)*z-S*(T+K)-w+R-D,
            (T+K-H)*w+(D*(R+D)-1)*z+S-(R+D)*(T+K),
            (1-D)*w-R,(1+D)*w-R)

def _interval(r):
    """Intersect strict affine half-lines using exact rational arithmetic."""
    at_zero,at_one = _affine_faces(r,Q(0)),_affine_faces(r,Q(1))
    lower,upper = None,None
    faces = []
    for name,b,f1 in zip(FACE_NAMES,at_zero,at_one):
        m = f1-b
        faces.append({"constraint":name,"slope":str(m),"intercept":str(b)})
        if m > 0:
            bound = -b/m
            lower = bound if lower is None else max(lower,bound)
        elif m < 0:
            bound = -b/m
            upper = bound if upper is None else min(upper,bound)
        elif b <= 0:
            return None,"a constant affine face is nonpositive: "+name
    assert lower is not None  # The first face is z-1.
    if upper is not None and upper <= lower:
        return None,"the strict affine lower and upper bounds do not overlap"
    witness = lower+1 if upper is None else (lower+upper)/2
    return {"lower":str(lower),"upper":None if upper is None else str(upper),
            "lower_included":False,"upper_included":False,
            "upper_unbounded":upper is None,"affine_faces":faces,
            "witness":str(witness)},None

def _weights(q):
    x,y,A,B,E,C,F = (q[k] for k in ("x","y","A","Bd","Be","Cd","Ce"))
    left = (1+x)*(1+y)-2*A*(1+y)+(C+F)*(1+x)-2*(B+E)
    right = (1+x)*(1+y)+2*A*(1+y)-(C+F)*(1+x)-2*(B+E)
    middle = (1-x)*(1+y-C-F)
    cross_d = (1-x)*(1-y-C+F)
    cross_e = (1-x)*(1-y+C-F)
    end_d = (1+x)*(1-y)-2*A*(1-y)+(1+x)*(C-F)-2*(B-E)
    end_e = (1+x)*(1-y)-2*A*(1-y)-(1+x)*(C-F)+2*(B-E)
    return [left,middle,cross_d,cross_e,middle,cross_d,cross_e,end_d,end_e,right]

def _point(q,reflected):
    x,y,A,B,C,F = (q[k] for k in ("x","y","A","Bd","Cd","Ce"))
    squares = {"a":x,"b":x,"c":A*C/B,"d":y*C/F,"e":y*F/C,
               "u":A*B/(x*C),"v":B*F/(y*A)}
    if reflected:
        squares = {"a":squares["d"],"b":squares["e"],"c":squares["c"],
                   "d":squares["a"],"e":squares["b"],"u":squares["v"],"v":squares["u"]}
    return {"oriented_coordinates":_strings(q),"fidelity_squares":_strings(squares),
            "fidelities_approx":{k:math.sqrt(float(v)) for k,v in squares.items()}}

def infer(data,parameter=None):
    """Return an exact singleton, an empty fiber, or the full open interval."""
    if not isinstance(data,dict) or set(data) != set(PAIRS):
        raise ValueError("input must have exactly the ten keys: "+",".join(PAIRS))
    p = [Q(str(data[k])) for k in PAIRS]
    if min(p) <= 0:
        raise ValueError("all ten weights must be strictly positive")
    total = sum(p)
    p = [v/total for v in p]
    left = p[2]+p[3] == p[5]+p[6]
    right = p[2]+p[5] == p[3]+p[6]
    if not (left or right):
        return {"kind":"outside_supported_strata","reason":"neither cherry-equality contrast vanishes"}
    reflected = not left
    if reflected:
        p = [p[i] for i in PAIR_FLIP]
    case = "both_equal" if left and right else ("right_equal" if reflected else "left_equal")
    base = {"cherry_case":case,
            "orientation":"(a,b,c,d,e,u,v)=(d,e,c,a,b,v,u)" if reflected else "original labels"}
    if not (p[1] == p[4] and p[2] == p[5] and p[3] == p[6]):
        return base | {"kind":"empty_fiber","reason":"within-cherry pattern equalities fail"}
    D = (p[2]+p[3])/2
    r = {"rho":p[1]/D,"sigma":(p[7]+p[8])/(2*D),
         "tau":(p[0]+p[9])/(2*D),"eta":(p[0]-p[9])/(2*D),
         "delta":(p[3]-p[2])/(2*D),"kappa":(p[7]-p[8])/(2*D)}
    det = r["kappa"]+r["delta"]*r["sigma"]
    numerator = r["sigma"]*(r["kappa"]*r["rho"]+r["delta"]*r["tau"])-r["kappa"]*r["eta"]
    base |= {"invariants":_strings(r),"determinant_factor":str(det)}
    if det:
        z = numerator/(r["rho"]*det)
        try:
            w,q = _chart(r,z)
        except ValueError as exc:
            return base | {"kind":"empty_fiber","reason":str(exc)}
        if not (z > 1 and w > 1 and _domain(q)):
            return base | {"kind":"empty_fiber","reason":"the unique algebraic inverse is outside the positive domain"}
        weights = _weights(q)
        if [v/sum(weights) for v in weights] != p:
            return base | {"kind":"empty_fiber","reason":"the reconstructed distribution does not match"}
        return base | {"kind":"unique","parameter":str(z)} | _point(q,reflected)
    if numerator:
        return base | {"kind":"empty_fiber","reason":"the two linear constraints are inconsistent"}
    interval,reason = _interval(r)
    if interval is None:
        return base | {"kind":"empty_fiber","reason":reason}
    witness = Q(interval["witness"])
    w,q = _chart(r,witness)
    weights = _weights(q)
    if not (witness > 1 and w > 1 and _domain(q)) or [v/sum(weights) for v in weights] != p:
        return base | {"kind":"empty_fiber","reason":"the interval witness does not reproduce a positive model observation"}
    result = base | {"kind":"one_parameter_fiber",
                     "parameter":"z = (1+a^2)/(1-a^2) in the indicated orientation",
                     "coordinate_formulas":FIBER_FORMULAS,"feasibility":FEASIBILITY,
                     "parameter_interval":interval,"witness_point":_point(q,reflected),
                     "nonemptiness":"certified by the displayed exact interval witness"}
    if parameter is not None:
        z = Q(str(parameter))
        w,q = _chart(r,z)
        if not (z > 1 and w > 1 and _domain(q)):
            raise ValueError("the proposed parameter does not satisfy the positive-domain inequalities")
        weights = _weights(q)
        if [v/sum(weights) for v in weights] != p:
            raise ValueError("the proposed fiber point does not reproduce the observation")
        result["evaluated_parameter"] = str(z)
        result["evaluated_point"] = _point(q,reflected)
    return result

def clock_inverse(result):
    """Restrict the exact inverse to roots in open edges with equal tip heights."""
    case = result.get("cherry_case")
    if result["kind"] in ("empty_fiber", "outside_supported_strata"):
        return {"kind": "empty", "points": []}
    if case != "both_equal":
        points = []
        if result["kind"] == "unique":
            f = {k: Q(v) for k,v in result["fidelity_squares"].items()}
            # A pendant outgroup has strictly smaller path fidelity than its sister.
            for out, sister, far, near, far_edge in (
                    ("a","b","d","u","v"), ("b","a","d","u","v"),
                    ("d","e","a","v","u"), ("e","d","a","v","u")):
                if (f[out] < f[sister] and f[sister] == f["c"] * f[near]
                        and f["c"] == f[far] * f[far_edge]):
                    points.append({"root_edge": out, "parameter": result["parameter"],
                                   "fidelity_squares": result["fidelity_squares"]})
        return {"kind": "finite" if points else "empty", "points": points}
    r = {key: Q(val) for key,val in result["invariants"].items()}
    R,S,T,H = (r[key] for key in ("rho","sigma","tau","eta"))
    if R <= 1 or S <= 1:
        return {"kind": "empty", "points": []}
    if R == S and not H:
        # The two gaps coincide, so only the middle outgroup is possible.
        bound = max(S, (T-S)/(S-1))
        z = bound + 1
        _, q = _chart(r,z)
        assert _domain(q) and q["A"] == q["Cd"] < q["Bd"]
        return {"kind": "open_ray", "root_edge": "c", "lower": str(bound),
                "witness": str(z), "witness_point": _point(q,False)}
    candidates = [("u",(T-S-H)/(R-1)),
                  ("v",(S*(T-R+H)/(S-1)-H)/R)]
    if S != R:
        candidates.append(("c",S+(S+1)*H/(S-R)))
    points = []
    for edge,z in candidates:
        if z <= 1 or H+R*z <= S:
            continue
        _,q = _chart(r,z)
        if not _domain(q):
            continue
        A,B,C = (q[k] for k in ("A","Bd","Cd"))
        if {"u": A == B < C, "v": C == B < A, "c": A == C < B}[edge]:
            points.append({"root_edge":edge,"parameter":str(z),**_point(q,False)})
    return {"kind":"finite" if points else "empty","points":points}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path,help="JSON with ten rational pair weights")
    parser.add_argument("--parameter",help="rational z at which to evaluate a nonunique fiber")
    parser.add_argument("--clock",action="store_true",
                        help="list the compatible binary clock models on this tree")
    args = parser.parse_args()
    if args.clock and args.parameter is not None:
        parser.error("evaluate individual parameters without the clock restriction")
    try:
        result = infer(json.loads(args.input.read_text(),parse_float=str),args.parameter)
        if args.clock:
            result = clock_inverse(result)
    except (ValueError,ZeroDivisionError,KeyError,TypeError,OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(result,indent=2))

if __name__ == "__main__":
    main()
