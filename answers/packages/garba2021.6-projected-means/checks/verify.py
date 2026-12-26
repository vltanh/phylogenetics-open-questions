#!/usr/bin/env python3
"""Independent symbolic checks and a numerical illustration, not a global optimizer.

Run from the question directory: python3 checks/verify.py
Requires sympy, numpy, scipy. The theorem itself uses none of these computations.
"""
from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.optimize import minimize_scalar


def main() -> None:
    x, y, z, p, s = sp.symbols("x y z p s", real=True)
    u, v, w, e, t = sp.symbols("u v w e t", real=True)
    h = sp.Matrix([[1, 1, 1, 1], [1, 1, -1, -1],
                   [1, -1, 1, -1], [1, -1, -1, 1]]) / 2

    def c(x, y, z):
        return sp.Matrix([[1, x, y, z], [x, 1, z, y],
                          [y, z, 1, x], [z, y, x, 1]])

    eigen = sp.diag(1+x+y+z, 1+x-y-z, 1-x+y-z, 1-x-y+z)
    assert h.T*h == sp.eye(4)
    assert sp.simplify(h.T*c(x,y,z)*h-eigen) == sp.zeros(4)
    pendant = sp.Matrix([[1,p*p,p*s*p,p*s*p], [p*p,1,p*s*p,p*s*p],
                         [p*s*p,p*s*p,1,p*p], [p*s*p,p*s*p,p*p,1]])
    assert sp.simplify(pendant-c(p*p,p*p*s,p*p*s)) == sp.zeros(4)

    # Treat the three logarithmic values as independent variables to verify
    # the exact rearrangement, without asking symbolic software to choose log branches.
    l0, l1, l3 = sp.symbols("l0 l1 l3", real=True)
    wrong = (l0-u)**2+2*(l1-v)**2+(l3-w)**2
    better = (l0-u)**2+(l3-v)**2+(l1-v)**2+(l1-w)**2
    assert sp.expand(wrong-better-2*(l3-l1)*(v-w)) == 0
    star = (sp.log(1+3*t)-u)**2+2*(sp.log(1-t)-v)**2+(sp.log(1-t)-w)**2
    split = ((sp.log(1+3*t+e)-u)**2+(sp.log(1-t+e)-v)**2
             +(sp.log(1-t-e)-v)**2+(sp.log(1-t-e)-w)**2)
    ds = sp.diff(star,t)
    dr = sp.diff(split,e).subs(e,0)
    assert sp.simplify(3*dr-ds-4*(w-v)/(1-t)) == 0
    assert sp.simplify(ds.subs(t,0)-(-6*u+4*v+2*w)) == 0

    # The sample barycenter is exactly the geometric mean of commuting inputs.
    a, b = sp.symbols("a b", positive=True)
    U, V, tail = 1+a+2*b, 1+a-2*b, 1-a
    assert sp.simplify(h.T*c(a,b,b)*h-sp.diag(U,V,tail,tail)) == sp.zeros(4)
    assert sp.simplify(h.T*c(b,a,b)*h-sp.diag(U,tail,V,tail)) == sp.zeros(4)

    sampled = []
    for aa in (0.05,0.2,0.5,0.8,0.95):
        for fraction in (0.0,0.1,0.4,0.9):
            bb = fraction*aa
            U0,V0,w0=1+aa+2*bb,1+aa-2*bb,1-aa
            uu,vv,ww=np.log(U0),0.5*(np.log(V0)+np.log(w0)),np.log(w0)
            assert ww<vv and 2*vv+ww<3*uu
            def fs(tt):
                return (np.log1p(3*tt)-uu)**2+2*(np.log1p(-tt)-vv)**2+(np.log1p(-tt)-ww)**2
            res=minimize_scalar(fs,bounds=(0.0,1.0-1e-10),method="bounded",
                                options={"xatol":1e-13})
            tt=float(res.x)
            deriv=2*(np.log1p(3*tt)-uu)/(1+3*tt)-2*(np.log1p(-tt)-ww)/(1-tt)
            assert deriv<0
            predicted=4*(ww-vv)/(3*(1-tt))
            assert abs(deriv-predicted)<2e-5
            sampled.append({"a":aa,"b":bb,"star_t":tt,
                            "star_objective":float(res.fun),"resolving_derivative":float(deriv)})
    report={
        "symbolic_identities":8,
        "parameter_pairs":len(sampled),
        "all_resolving_derivatives_negative":True,
        "illustration":next(r for r in sampled if r["a"]==0.8 and r["b"]==0.32000000000000006),
        "scope":"Symbolic identities and local derivative diagnostics only; no global numerical minimizer claim.",
        "check_type":"source and finite examples",
    }
    path=Path(__file__).with_name("verification.json")
    path.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    main()
