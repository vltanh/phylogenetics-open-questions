#!/usr/bin/env python3
"""Independent exact identities and site-pattern integration; never invokes Lean."""
from pathlib import Path
import json
import subprocess
import sys
import numpy as np
import scipy
import sympy as sp
from scipy.integrate import quad_vec
from scipy.linalg import expm
from scipy.special import roots_laguerre, roots_legendre
from reconstruct import reconstruct_reversible, reconstruct_f81

ROOT = Path(__file__).resolve().parents[1]


def exact_identities():
    c, lam, gap, z = sp.symbols("c lam gap z", positive=True)
    x = sp.symbols("x", nonnegative=True)
    tail = sp.integrate(c * sp.exp(-c*x) * sp.exp(-lam*x), (x, 0, sp.oo))
    finite = sp.integrate(c * sp.exp(-c*x) * sp.exp(-lam*x), (x, 0, gap))
    assert sp.simplify(tail - c/(c+lam)) == 0
    assert sp.simplify(finite - c/(c+lam)*(1-sp.exp(-(c+lam)*gap))) == 0
    early = finite * c/(c+2*lam)
    late = sp.exp(-(c+lam)*gap) * (3*c)/(3*c+3*lam) * c/(c+2*lam)
    assert sp.simplify(early+late - c*c/((c+lam)*(c+2*lam))) == 0
    R = (2+z)**2/(4*(1+z))
    delta = z*(z+2)/(4*(1+z))
    assert sp.factor(R*(R-1)-delta**2) == 0
    assert sp.factor(2*(R-1+delta)-z) == 0
    a, b, th = sp.symbols("a b th", positive=True)
    derivative = sp.diff((b/a)*sp.log(1+a*th)-sp.log(1+b*th), th)
    assert sp.factor(derivative-b*(b-a)*th/((1+a*th)*(1+b*th))) == 0
    # Exact finite-state pruning with arbitrary three edge decay variables.
    e1, ei, e2 = sp.symbols("e1 ei e2")
    pi = sp.Matrix([[sp.Rational(1,10), sp.Rational(2,10), sp.Rational(3,10), sp.Rational(4,10)]])
    f = sp.Matrix([sp.Rational(9,10), -sp.Rational(1,10), -sp.Rational(1,10), -sp.Rational(1,10)])
    P = lambda e: sp.ones(4, 1)*pi + e*(sp.eye(4)-sp.ones(4, 1)*pi)
    tip = P(e1)*f
    cherry = P(ei)*tip.applyfunc(lambda v: v*v)
    third_tip = P(e2)*f
    pruning = sum(pi[i]*cherry[i]*third_tip[i] for i in range(4))
    third = sum(pi[i]*f[i]**3 for i in range(4))
    assert sp.expand(pruning-e1**2*ei*e2*third) == 0
    return 7


def pair_from_pruning(pi, Q, theta, age):
    c = 2/theta
    def integrand(x):
        K = expm(Q*(age+x))
        return c*np.exp(-c*x)*(K.T@np.diag(pi)@K)
    answer, error = quad_vec(integrand, 0, np.inf, epsabs=2e-12, epsrel=2e-12)
    return answer


def triple_from_pruning(pi, lam, theta, t1, t2, order=40):
    k = len(pi)
    c, gap = 2/theta, t2-t1
    P = lambda t: np.tile(pi, (k, 1))+np.exp(-lam*t)*(np.eye(k)-np.tile(pi, (k, 1)))
    def tensor(a, b):
        return np.einsum("r,rs,sa,sb,rc->abc", pi, P(b-a), P(a), P(a), P(b))
    xs, ws = roots_laguerre(order)
    xf, wf = roots_legendre(order)
    T = np.zeros((k, k, k))
    if gap > 0:
        for x, w in zip((xf+1)*gap/2, wf*gap/2):
            for y, v in zip(xs/c, ws):
                T += w*c*np.exp(-c*x)*v*tensor(t1+x, t2+y)
    for x, w in zip(xs/(3*c), ws):
        for y, v in zip(xs/c, ws):
            A = tensor(t2+x, t2+x+y)
            # Three actual late gene-tree topologies, each with probability 1/3.
            T += np.exp(-c*gap)*w*v*(A+A.transpose(0,2,1)+A.transpose(2,0,1))/3
    return T


def numerical_checks():
    rng = np.random.default_rng(20261130)
    errors = {"Q": 0.0, "theta": 0.0, "age": 0.0, "triple_mass": 0.0, "triple_moment": 0.0}
    for trial in range(20):
        pi = rng.dirichlet(np.full(4, 3.0))
        E = rng.uniform(.2, 2, (4, 4)); E = (E+E.T)/2
        Q = E*pi[None, :]; np.fill_diagonal(Q, 0); np.fill_diagonal(Q, -Q.sum(axis=1))
        Q /= -np.dot(pi, np.diag(Q))
        theta = rng.uniform(.15, 1.5)
        ages = np.array([rng.uniform(.1, .4), rng.uniform(.6, 1.1), rng.uniform(.2, .8)])
        pairs = [pair_from_pruning(pi, Q, theta, t) for t in ages]
        result = reconstruct_reversible(pairs)
        errors["Q"] = max(errors["Q"], float(np.max(abs(result.Q-Q))))
        errors["theta"] = max(errors["theta"], abs(result.theta-theta))
        errors["age"] = max(errors["age"], float(np.max(abs(result.ages-ages))))
    # Repeated nonzero eigenspaces are explicitly tested with K80.
    pi = np.full(4, .25)
    Q = np.array([[-4, 2, 1, 1], [2, -4, 1, 1], [1, 1, -4, 2], [1, 1, 2, -4]], float)/4
    pairs = [pair_from_pruning(pi, Q, .7, t) for t in [.2, .8]]
    result = reconstruct_reversible(pairs)
    assert np.max(abs(result.Q-Q)) < 1e-10 and abs(result.theta-.7) < 1e-10
    f81_cases = [([.1,.2,.3,.4], .7, .3, .9), ([.25]*4, .4, .2, .7),
                 ([.1,.3,.6], .9, .3, .3), ([.2,.3,.5], .2, .1, .8),
                 ([.3,.7], .5, .2, .6), ([.1,.2,.3,.4], 1.3, .25, .25)]
    for pi, theta, t1, t2 in f81_cases:
        pi = np.asarray(pi)
        lam = 1/(1-pi@pi)
        T = triple_from_pruning(pi, lam, theta, t1, t2)
        P12, P13 = T.sum(axis=2), T.sum(axis=1)
        result = reconstruct_f81(P12, P13, T)
        errors["theta"] = max(errors["theta"], abs(result.theta-theta))
        errors["age"] = max(errors["age"], float(np.max(abs(result.ages-[t1,t2]))))
        errors["triple_mass"] = max(errors["triple_mass"], abs(float(T.sum())-1))
        f = np.eye(len(pi))[np.argmin(pi)]-min(pi)
        moment = np.einsum("abc,a,b,c->", T, f, f, f)/(pi@f**3)
        formula = np.exp(-lam*(t1+2*t2))/((1+theta*lam/2)*(1+theta*lam))
        errors["triple_moment"] = max(errors["triple_moment"], abs(moment-formula))
    # Exact-domain diagnostics: unequal ages, common marginals, F81, binary symmetry.
    rejections = 0
    try: reconstruct_reversible(np.empty((0, 4, 4)))
    except ValueError: rejections += 1
    bad = [pairs[0], pairs[0]]
    try: reconstruct_reversible(bad)
    except ValueError: rejections += 1
    bad = np.array(pairs); bad[1,0,0] += .01
    try: reconstruct_reversible(bad)
    except ValueError: rejections += 1
    pi = np.full(4, .25); Q = (np.tile(pi,(4,1))-np.eye(4))/(1-pi@pi)
    try: reconstruct_reversible([pair_from_pruning(pi,Q,.5,t) for t in [.2,.6]])
    except ValueError: rejections += 1
    pi = np.array([.5,.5]); T = triple_from_pruning(pi,2.,.5,.2,.6)
    try: reconstruct_f81(T.sum(axis=2),T.sum(axis=1),T)
    except ValueError: rejections += 1
    assert rejections == 5
    assert max(errors.values()) < 2e-8, errors
    return {"general_GTR_cases": 20, "repeated_spectrum_K80_cases": 1,
            "full_site_pattern_F81_triples": 6, "explicit_rejection_cases": rejections,
            "max_absolute_errors": errors}


def main():
    out = {"exact_symbolic_identities": exact_identities(), **numerical_checks(),
           "versions": {"python": sys.version.split()[0], "numpy": np.__version__,
                        "scipy": scipy.__version__, "sympy": sp.__version__},
           "lean_compilation": "not run", "status": "passed"}
    (ROOT/"checks/verification.json").write_text(json.dumps(out, indent=2)+"\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
