#!/usr/bin/env python3
"""Independent literal-lineage, symbolic and rational certificate checks."""
from fractions import Fraction as F
from itertools import combinations, permutations
import json
import math
from pathlib import Path
import random

import numpy as np
import sympy as S
from scipy.linalg import expm

from solve import reduced_generator, solve

ROOT = Path(__file__).resolve().parent
STATES = list(permutations(range(4), 3))
INDEX = {s: i for i, s in enumerate(STATES)}
PAIRS = list(combinations(range(3), 2))
REPS = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (2, 0, 3), (3, 0, 2)]


def rates(shape, x, y, z):
    def rate(i, j):
        if i == j:
            return 0
        if max(i, j) < 2:
            return x
        if shape == "fork" and min(i, j) >= 2:
            return y
        if shape == "caterpillar" and max(i, j) < 3:
            return y
        return z
    return rate


def full_generator(shape, x, y, z):
    """Forward 27-state CTMC: 24 placements plus three absorbed rooted triples."""
    r = rates(shape, x, y, z)
    Q = np.zeros((27, 27))
    for i, st in enumerate(STATES):
        for recipient in range(3):
            for donor in range(4):
                if donor == st[recipient]:
                    continue
                weight = r(donor, st[recipient])
                if donor in st:
                    pair = tuple(sorted((recipient, st.index(donor))))
                    target = 24 + PAIRS.index(pair)
                else:
                    target_state = list(st)
                    target_state[recipient] = donor
                    target = INDEX[tuple(target_state)]
                Q[i, target] += weight
                Q[i, i] -= weight
    return Q


def terminal(shape, older):
    # Independent direct integration of competing pair hazards in all 6 assignments.
    close = (1, 2) if shape == "fork" else (0, 1)
    older_states = list(permutations(range(3), 3))
    values = np.zeros((6, 3))
    for j, st in enumerate(older_states):
        winner = next(k for k, (a, b) in enumerate(PAIRS) if tuple(sorted((st[a], st[b]))) == close)
        values[j, winner] = 1.0
    for e in reversed(older):
        K = np.zeros((9, 9))
        y, z, dt = e["close"], e["far"], e["duration"]
        for j, st in enumerate(older_states):
            for k, (a, b) in enumerate(PAIRS):
                v = 2 * (y if tuple(sorted((st[a], st[b]))) == close else z)
                K[j, 6+k] = v
                K[j, j] -= v
        values = (expm(dt*K) @ np.vstack([values, np.eye(3)]))[:6]
    out = np.zeros((27, 3))
    out[24:] = np.eye(3)
    for j, st in enumerate(STATES):
        collapsed = tuple(0 if s < 2 else s-1 for s in st)
        if len(set(collapsed)) < 3:
            winner = next(k for k, (a, b) in enumerate(PAIRS) if collapsed[a] == collapsed[b])
            out[j, winner] = 1
        else:
            out[j] = values[older_states.index(collapsed)]
    return out


def literal_probabilities(data, subset):
    p = np.zeros(27)
    p[INDEX[subset]] = 1
    for e in data["recent"]:
        p = p @ expm(e["duration"] * full_generator(data["shape"], e["x"], e["y"], e["z"]))
    return p @ terminal(data["shape"], data.get("older", []))


def symbolic_checks():
    x, y, z = S.symbols("x y z")
    u, v, w, r, s = h = S.symbols("u v w r s")
    lift = {}
    for p, value in zip(REPS, h):
        for swap in (False, True):
            q = tuple((1-i if i < 2 else i) if swap else i for i in p)
            lift[q] = value
            lift[(q[0], q[2], q[1])] = -value
    for p in STATES:
        lift.setdefault(p, 0)
    drift = [-(2*x+4*y+3*z)*u+z*(s+v-w)+2*(x-y),
             -(2*x+2*y+5*z)*v+z*u+y*(r+w)+2*(x-z),
             -(3*y+5*z)*w-z*u+y*v+2*(y-z),
             -(3*y+5*z)*r+y*v+2*(y-z),
             -(3*y+5*z)*s+z*u]
    for shape in ("caterpillar", "fork"):
        if shape == "caterpillar":
            H = lift
            DH = {p: S.sympify(lift[p]).subs(dict(zip(h, drift)), simultaneous=True) for p in STATES}
        else:
            U, V = S.symbols("U V")
            H = {p: S.sympify(lift[p]).subs({u: U, v: U, w: 0, r: -V, s: -V}) for p in STATES}
            du = -(2*x+6*z)*U-z*V+2*(x-z)
            dv = -(2*y+6*z)*V-z*U+2*(y-z)
            DH = {p: H[p].subs({U: du, V: dv}, simultaneous=True) for p in STATES}
        rate = rates(shape, x, y, z)
        for p in STATES:
            d = 0
            for recipient in range(3):
                for donor in range(4):
                    if donor == p[recipient]:
                        continue
                    if donor in p:
                        pair = tuple(sorted((recipient, p.index(donor))))
                        nxt = 1 if pair == (0, 1) else (-1 if pair == (0, 2) else 0)
                    else:
                        nxt_state = list(p)
                        nxt_state[recipient] = donor
                        nxt = H[tuple(nxt_state)]
                    d += rate(donor, p[recipient]) * (nxt-H[p])
            assert S.expand(d-DH[p]) == 0, (shape, p)
    f = [a.subs(r, w+s) for a in drift]
    expected_p = -(2*x+2*y+6*z)*(v-u)+2*(y-z)*u+(2*y+z)*w+(y-z)*s+2*(y-z)
    expected_q = -5*(y+z)*(v+s-w)+3*y*s+3*z*u+2*(x-y)*(1-v)
    assert S.expand(f[1]-f[0]-expected_p) == 0
    assert S.expand(f[1]+f[4]-f[2]-expected_q) == 0
    assert S.expand(f[3]-f[2]-f[4]) == 0
    # Verify every box row's absolute weight sum and every cone diagonal bound.
    a, b, c = S.symbols("a b c", nonnegative=True)
    x, y, z = a+b+c, b+c, c
    budget = 2*x+4*y+6*z
    for diag in [2*x+4*y+3*z,2*x+2*y+5*z,3*y+5*z,2*x+2*y+6*z,5*(y+z),2*x+7*z]:
        assert all(v >= 0 for v in S.Poly(S.expand(budget-diag), a,b,c).coeffs())
    return 48


def exp_interval(x, n=14):
    assert 0 <= x <= 1 and n % 2 == 0
    even = sum(((-x)**k/F(math.factorial(k)) for k in range(n+1)), F(0))
    odd = even + (-x)**(n+1)/F(math.factorial(n+1))
    return odd, even


def exact_counterexample():
    c, t, d = F(7,5), F(1,100), F(1,10000)
    A = 4*(c-1)/(2*c+7)
    loA, hiA = exp_interval((2*c+7)*t)
    loB, hiB = exp_interval((2*c+5)*t)
    lower = (A+(1+d-A)*loA-(1-d)*hiB)/2
    upper = (A+(1+d-A)*hiA-(1-d)*loB)/2
    assert lower < upper < -F(1,1000)
    return {"c":str(c),"t":str(t),"d":str(d),"lower":str(lower),"upper":str(upper),
            "decimal_endpoint_approximations":[float(lower),float(upper)],"certified_below":"-1/1000"}


def numerical_checks():
    rng = random.Random(20261129)
    comparisons = 0
    safe_forks = 0
    maxerr = 0.0
    for k in range(60):
        recent = []
        for _ in range(1+k%3):
            z = rng.choice([0.0,0.05,0.2,0.8])
            y = z+rng.choice([0.0,0.1,0.5,1.1])
            x = y+rng.choice([0.0,0.3,1.0])
            recent.append(dict(x=x,y=y,z=z,duration=rng.choice([0.0,0.03,0.2,0.7])))
        older = [dict(close=1.2,far=0.3,duration=0.2),dict(close=0.4,far=0.4,duration=0.4)]
        if k == 0:
            recent = [dict(x=0,y=0,z=0,duration=1)]
            older = []
        for shape in ("caterpillar","fork"):
            data = dict(shape=shape,recent=recent,older=older)
            ans = solve(data)
            if shape == "caterpillar" or ans["uniform_sufficient_condition"]:
                assert ans["minimum_matching_gap"] > 0
                assert ans["minimum_matching_gap"] + 2e-14 >= ans["proved_gap_lower_bound_if_condition_holds"]
            if shape == "fork" and ans["uniform_sufficient_condition"]:
                safe_forks += 1
            predictions = list(ans["triple_probabilities"].values())
            for subset, prediction in zip(combinations(range(4),3), predictions):
                p = literal_probabilities(data, subset)
                if shape == "fork" and subset in [(0,2,3),(1,2,3)]:
                    p = p[[2,0,1]]
                err = float(np.max(np.abs(p-np.array(prediction))))
                maxerr = max(maxerr,err)
                assert err < 2e-12, (data,subset,p,prediction,err)
                assert abs(sum(prediction)-1) < 1e-12 and min(prediction) > -1e-12
                comparisons += 1
    # Equal-near closed form against the literal ancestry chain.
    for c in [1,1.2,1.4,1.49,1.5,2,5]:
        for t in [0.001,0.01,0.1,1]:
            for d in [0.0001,0.1,0.9,1]:
                A=4*(c-1)/(2*c+7)
                V=(A+(1+d-A)*math.exp(-(2*c+7)*t)-(1-d)*math.exp(-(2*c+5)*t))/2
                data=dict(shape="fork",recent=[dict(x=c,y=c,z=1,duration=t)],
                          older=[dict(close=1,far=1,duration=-math.log(d)/6)])
                p=literal_probabilities(data,(0,2,3))
                assert abs((p[2]-p[0])-V)<2e-12
                comparisons += 1
    return comparisons,safe_forks,maxerr


if __name__ == "__main__":
    symbolic = symbolic_checks()
    comparisons,safe,maxerr = numerical_checks()
    certificate = exact_counterexample()
    report = {"symbolic_literal_placement_identities":symbolic,
              "literal_probability_or_closed_form_comparisons":comparisons,
              "safe_fork_profiles":safe,"maximum_float_discrepancy":maxerr,
              "exact_counterexample":certificate,
              "lean_compiled":False,"scope":"finite independent checks; not a substitute for the proofs"}
    (ROOT/"report.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))
