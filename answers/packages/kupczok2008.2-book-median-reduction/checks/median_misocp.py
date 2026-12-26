#!/usr/bin/env python3
"""Global BHV median model, exact rational replay, and polynomial NRA thresholds.

The numerical MISOCP solver supplies candidates only.  Rational replay proves
path feasibility and an objective upper bound.  A separate exact polynomial
NRA query can establish a global lower bound.  The general finite algebraic
optimizer in the paper uses real quantifier elimination; it is not implemented
by calling a floating-point optimizer or by declaring bisection exact.
"""
from __future__ import annotations
import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import time
import warnings

if not __debug__:
    raise RuntimeError("Certificate checks require normal Python execution, without -O")


def rational(x):
    if isinstance(x, bool) or isinstance(x, float):
        raise ValueError("Use integers or exact rational strings, not floats or booleans")
    return Q(x)


def qtext(x):
    x = Q(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def compatible(a, b, taxa, rooted):
    a, b, u = set(a), set(b), set(taxa)
    if rooted:
        return not (a & b) or a <= b or b <= a
    return any(not s for s in (a & b, a & (u-b), (u-a) & b, (u-a) & (u-b)))


@dataclass
class Instance:
    taxa: tuple[str, ...]
    rooted: bool
    pendant: bool
    splits: tuple[tuple[str, ...], ...]
    data: list[list[Q]]
    weight: list[Q]
    maximum: list[Q]
    bad: list[tuple[int, int]]
    dimension: int
    legs: int
    cap: Q

    @property
    def n(self): return len(self.data)

    @property
    def m(self): return len(self.splits)

    def canonical(self):
        return {"taxa": self.taxa, "rooted": self.rooted, "pendant": self.pendant,
                "splits": self.splits, "data": [[qtext(x) for x in p] for p in self.data],
                "weights": list(map(qtext, self.weight)), "legs": self.legs}

    def digest(self):
        return sha256(json.dumps(self.canonical(), sort_keys=True).encode()).hexdigest()

    def sizes(self):
        n, m, L = self.n, self.m, self.legs
        return {"observations": n, "input_split_axes": m, "internal_dimension": self.dimension,
                "legs_per_path": L, "binary_variables": n*L*m,
                "continuous_variables": m+n*(L+1)*m+n*L,
                "lorentz_cones": n*L, "incompatibility_constraints": n*L*len(self.bad),
                "topologies_enumerated_to_construct_model": 0}


def parse(raw):
    taxa = tuple(sorted(raw["taxa"]))
    if any(not isinstance(x, str) for x in taxa) or len(set(taxa)) != len(taxa):
        raise ValueError("Taxon labels must be distinct strings")
    rooted = raw.get("rooted", False)
    pendant = raw.get("include_pendant", False)
    if not isinstance(rooted, bool) or not isinstance(pendant, bool):
        raise ValueError("rooted and include_pendant must be booleans")
    if len(taxa) < (2 if rooted else 3):
        raise ValueError("Need at least two rooted or three unrooted leaves")
    u = set(taxa)
    rows, weights, union = [], [], set()
    for tree in raw.get("trees", []):
        w = rational(tree.get("weight", 1))
        if w < 0: raise ValueError("Weights must be nonnegative")
        row = {}
        for edge in tree.get("edges", []):
            part = edge["split"]
            if len(part) != len(set(part)) or not set(part) < u or not part:
                raise ValueError("Each split side must be a nonempty proper taxon subset")
            a = tuple(sorted(part))
            if not rooted:
                b = tuple(sorted(u-set(a)))
                a = min(a, b, key=lambda s: (len(s), s))
            if len(a) == 1 and not pendant:
                raise ValueError("Pendant edges require include_pendant=true")
            if a in row: raise ValueError("Duplicate split after canonicalization")
            length = rational(edge["length"])
            if length < 0: raise ValueError("Lengths must be nonnegative")
            row[a] = length
        positive = [a for a, length in row.items() if length > 0]
        if any(not compatible(a, b, taxa, rooted)
               for k, a in enumerate(positive) for b in positive[k+1:]):
            raise ValueError("An observation contains incompatible positive splits")
        row = {a: row[a] for a in positive}
        rows.append(row); weights.append(w); union.update(positive)
    splits = tuple(sorted(union, key=lambda s: (len(s), s)))
    data = [[row.get(a, Q(0)) for a in splits] for row in rows]
    maximum = [max((row[e] for row in data), default=Q(0)) for e in range(len(splits))]
    bad = [(e, f) for e in range(len(splits)) for f in range(e+1, len(splits))
           if not compatible(splits[e], splits[f], taxa, rooted)]
    d = len(taxa) - (2 if rooted else 3)
    return Instance(taxa, rooted, pendant, splits, data, weights, maximum, bad,
                    d, d+1, 1+sum((x*x for x in maximum), Q(0)))


def ceil_sqrt(q, denominator=10**8):
    q = Q(q)
    if q < 0 or denominator < 1: raise ValueError("Invalid square-root bound")
    n, d = q.numerator*denominator**2, q.denominator
    k = isqrt(n//d)
    if k*k*d < n: k += 1
    return Q(k, denominator)


def certificate(D, x, nodes, masks, denominator=10**8):
    tau = [[min(D.cap, ceil_sqrt(sum(((nodes[i][t+1][e]-nodes[i][t][e])**2
                 for e in range(D.m)), Q(0)), denominator))
             for t in range(D.legs)] for i in range(D.n)]
    objective = sum((D.weight[i]*sum(tau[i], Q(0)) for i in range(D.n)), Q(0))
    out = {"format": "bhv-median-path-upper-v1", "input_sha256": D.digest(),
           "center": list(map(qtext, x)), "nodes": [[[qtext(q) for q in p] for p in row] for row in nodes],
           "masks": masks, "tau": [[qtext(q) for q in row] for row in tau],
           "objective_upper": qtext(objective)}
    replay(D, out)
    return out


def replay(D, cert):
    if cert.get("format") != "bhv-median-path-upper-v1" or cert.get("input_sha256") != D.digest():
        raise ValueError("Certificate format or input hash mismatch")
    x = list(map(rational, cert["center"]))
    v = [[[rational(q) for q in p] for p in row] for row in cert["nodes"]]
    z = cert["masks"]
    tau = [[rational(q) for q in row] for row in cert["tau"]]
    assert len(x) == D.m and len(v) == len(z) == len(tau) == D.n
    assert all(0 <= a <= M for a, M in zip(x, D.maximum))
    assert all(x[e] == 0 or x[f] == 0 for e, f in D.bad)
    for i in range(D.n):
        assert len(v[i]) == D.legs+1 and len(z[i]) == len(tau[i]) == D.legs
        assert v[i][0] == x and v[i][-1] == D.data[i]
        for p in v[i]:
            assert len(p) == D.m and all(0 <= a <= M for a, M in zip(p, D.maximum))
        for t in range(D.legs):
            assert len(z[i][t]) == D.m and all(type(b) is bool for b in z[i][t])
            assert all(not (z[i][t][e] and z[i][t][f]) for e, f in D.bad)
            assert all(z[i][t][e] or (v[i][t][e] == v[i][t+1][e] == 0) for e in range(D.m))
            q = sum(((v[i][t+1][e]-v[i][t][e])**2 for e in range(D.m)), Q(0))
            assert 0 <= tau[i][t] <= D.cap and q <= tau[i][t]**2
    upper = sum((D.weight[i]*sum(tau[i], Q(0)) for i in range(D.n)), Q(0))
    assert upper == rational(cert["objective_upper"])
    return {"status": "exact-rational-feasible", "objective_upper": qtext(upper),
            "global_lower_bound_certified": False}


def origin_certificate(D, denominator=10**8):
    x = [Q(0)]*D.m
    nodes = [[x.copy() for _ in range(D.legs)]+[row.copy()] for row in D.data]
    masks = [[[bool(a or b) for a, b in zip(row[t], row[t+1])]
              for t in range(D.legs)] for row in nodes]
    return certificate(D, x, nodes, masks, denominator)


def replay_axis_dual(D, cert, upper_certificate=None):
    """Finite exact global lower bound; compatible subsets are checked here.

    This optional certificate replay can be exponential in m.  The model
    construction itself never enumerates these subsets or tree topologies.
    Coefficients on every off-input axis are implicitly zero.
    """
    if cert.get("format") != "bhv-median-axis-dual-v1" or cert.get("input_sha256") != D.digest():
        raise ValueError("Dual certificate format or input hash mismatch")
    g = [[rational(a) for a in row] for row in cert["coefficients"]]
    assert len(g) == D.n and all(len(row) == D.m for row in g)
    assert all(sum((row[e] for row in g), Q(0)) == 0 for e in range(D.m))
    checked = 0
    for S in range(1 << D.m):
        if any((S >> e) & 1 and (S >> f) & 1 for e, f in D.bad): continue
        checked += 1
        for i in range(D.n):
            assert sum((g[i][e]**2 for e in range(D.m) if (S >> e) & 1), Q(0)) <= D.weight[i]**2
    lower = -sum((g[i][e]*D.data[i][e] for i in range(D.n) for e in range(D.m)), Q(0))
    assert lower == rational(cert["objective_lower"])
    result = {"status": "exact-rational-global-lower", "objective_lower": qtext(lower),
              "compatible_axis_sets_checked": checked, "kernel_proof_checked": False}
    if upper_certificate is not None:
        replay(D, upper_certificate)
        upper = rational(upper_certificate["objective_upper"])
        assert lower <= upper
        result.update(objective_upper=qtext(upper), certified_gap=qtext(upper-lower),
                      exact_global_optimum=(lower == upper))
        if lower == upper:
            result["strict_threshold_infeasible_below"] = qtext(lower)
    return result


def numerical_solve(D, solver="ECOS_BB", max_nodes=10000, denominator=10**8):
    if not D.n or not D.m or all(w == 0 for w in D.weight):
        c = origin_certificate(D, denominator)
        return {"status": "trivial-exact", "candidate": c, "sizes": D.sizes()}
    import numpy as np
    import cvxpy as cp
    M = np.array(list(map(float, D.maximum)))
    data = np.array([[float(q) for q in p] for p in D.data])
    x = cp.Variable(D.m)
    v = cp.Variable((D.n, D.legs+1, D.m))
    tau = cp.Variable((D.n, D.legs))
    z = cp.Variable((D.n, D.legs, D.m), boolean=True)
    constraints = [x >= 0, x <= M, v >= 0, v <= M, tau >= 0, tau <= float(D.cap),
                   v[:, 0, :] == cp.reshape(x, (1, D.m), order="C"), v[:, -1, :] == data,
                   v[:, :-1, :] <= cp.multiply(z, M), v[:, 1:, :] <= cp.multiply(z, M)]
    constraints += [z[:, :, e]+z[:, :, f] <= 1 for e, f in D.bad]
    constraints += [cp.SOC(tau[i, t], v[i, t+1, :]-v[i, t, :])
                    for i in range(D.n) for t in range(D.legs)]
    problem = cp.Problem(cp.Minimize(cp.sum(cp.multiply(np.array(list(map(float, D.weight))),
                                                        cp.sum(tau, axis=1)))), constraints)
    options = {"mi_max_iters": max_nodes, "abstol": 1e-9, "reltol": 1e-9, "feastol": 1e-9} if solver == "ECOS_BB" else {}
    before = time.monotonic()
    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        problem.solve(solver=solver, **options)
    if x.value is None or z.value is None:
        raise RuntimeError(f"Numerical solver returned no candidate: {problem.status}")
    masks = [[[bool(z.value[i, t, e] >= .5) for e in range(D.m)]
              for t in range(D.legs)] for i in range(D.n)]
    for row in masks:
        assert all(not (mask[e] and mask[f]) for mask in row for e, f in D.bad)
    def rnd(a, e):
        return min(D.maximum[e], max(Q(0), Q(round(float(a)*denominator), denominator)))
    xc = [rnd(x.value[e], e) if all(masks[i][0][e] for i in range(D.n)) else Q(0)
          for e in range(D.m)]
    vc = []
    for i in range(D.n):
        row = [xc.copy()]
        for t in range(1, D.legs):
            row.append([rnd(v.value[i, t, e], e) if masks[i][t-1][e] and masks[i][t][e] else Q(0)
                        for e in range(D.m)])
        row.append(D.data[i].copy())
        vc.append(row)
    c = certificate(D, xc, vc, masks, denominator)
    return {"status": "numerical-candidate-with-exact-feasible-replay", "solver": solver,
            "solver_status": problem.status, "numerical_objective": problem.value,
            "elapsed_seconds": time.monotonic()-before, "sizes": D.sizes(), "candidate": c,
            "warnings": [str(w.message) for w in caught],
            "global_optimality_certified": False}


def threshold_model(D, q, strict=False, timeout_ms=None):
    """Exact polynomial NRA. Existential masks are eliminated locally.

    A compatible segment is exactly the disjunction saying that, for each
    incompatible pair, one coordinate vanishes at both endpoints.  This is
    equivalent to existence of the binary mask used by the MISOCP.
    """
    import z3
    q = Q(q)
    def real(a): return z3.RealVal(qtext(a))
    solver = z3.SolverFor("QF_NRA")
    if timeout_ms is not None:
        if timeout_ms < 1: raise ValueError("timeout_ms must be positive")
        solver.set(timeout=timeout_ms)
    x = [z3.Real(f"x_{e}") for e in range(D.m)]
    v = [[[z3.Real(f"v_{i}_{t}_{e}") for e in range(D.m)]
          for t in range(D.legs+1)] for i in range(D.n)]
    tau = [[z3.Real(f"tau_{i}_{t}") for t in range(D.legs)] for i in range(D.n)]
    for e in range(D.m): solver.add(x[e] >= 0, x[e] <= real(D.maximum[e]))
    for e, f in D.bad: solver.add(z3.Or(x[e] == 0, x[f] == 0))
    for i in range(D.n):
        for t in range(D.legs+1):
            for e in range(D.m):
                solver.add(v[i][t][e] >= 0, v[i][t][e] <= real(D.maximum[e]))
        for e in range(D.m):
            solver.add(v[i][0][e] == x[e], v[i][-1][e] == real(D.data[i][e]))
        for t in range(D.legs):
            solver.add(tau[i][t] >= 0, tau[i][t] <= real(D.cap))
            solver.add(z3.Sum([(v[i][t+1][e]-v[i][t][e])**2 for e in range(D.m)]) <= tau[i][t]**2)
            for e, f in D.bad:
                solver.add(z3.Or(z3.And(v[i][t][e] == 0, v[i][t+1][e] == 0),
                                 z3.And(v[i][t][f] == 0, v[i][t+1][f] == 0)))
    value = z3.Sum([real(D.weight[i])*z3.Sum(tau[i]) for i in range(D.n)])
    if D.n == 0: value = real(0)
    solver.add(value < real(q) if strict else value <= real(q))
    return solver, x, v, tau, value


def threshold(D, q, strict=False, timeout_ms=None, smt2_path=None):
    import z3
    solver, x, v, tau, value = threshold_model(D, q, strict, timeout_ms)
    if smt2_path: Path(smt2_path).write_text(solver.to_smt2())
    before = time.monotonic()
    answer = solver.check()
    out = {"status": str(answer), "threshold": qtext(q), "strict": strict,
           "arithmetic": "exact polynomial real arithmetic", "backend": "Z3 QF_NRA/NLSAT",
           "backend_version": z3.get_version_string(), "input_sha256": D.digest(),
           "elapsed_seconds": time.monotonic()-before, "kernel_proof_checked": False}
    if answer == z3.sat:
        model = solver.model()
        def exact(a): return model.eval(a, model_completion=True).sexpr()
        out["exact_algebraic_witness"] = {"center": list(map(exact, x)),
             "nodes": [[[exact(a) for a in p] for p in row] for row in v],
             "tau": [[exact(a) for a in row] for row in tau], "objective": exact(value)}
    elif answer == z3.unknown:
        out["reason"] = solver.reason_unknown()
    elif strict:
        out["certified_global_lower_bound"] = qtext(q)
    else:
        out["conclusion"] = "Every BHV tree has objective strictly greater than this threshold"
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode", choices=["sizes", "solve", "replay", "dual", "threshold"])
    ap.add_argument("input", type=Path)
    ap.add_argument("--certificate", type=Path)
    ap.add_argument("--dual-certificate", type=Path)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--q", type=rational)
    ap.add_argument("--strict", action="store_true")
    ap.add_argument("--timeout-ms", type=int)
    ap.add_argument("--smt2", type=Path)
    ap.add_argument("--solver", default="ECOS_BB")
    ap.add_argument("--max-nodes", type=int, default=10000)
    args = ap.parse_args()
    D = parse(json.loads(args.input.read_text()))
    if args.mode == "sizes": result = D.sizes()
    elif args.mode == "solve":
        result = numerical_solve(D, args.solver, args.max_nodes)
        if args.certificate: args.certificate.write_text(json.dumps(result["candidate"], indent=2)+"\n")
    elif args.mode == "replay":
        if not args.certificate: ap.error("replay needs --certificate")
        result = replay(D, json.loads(args.certificate.read_text()))
    elif args.mode == "dual":
        if not args.dual_certificate: ap.error("dual needs --dual-certificate")
        result = replay_axis_dual(D, json.loads(args.dual_certificate.read_text()),
                    json.loads(args.certificate.read_text()) if args.certificate else None)
    else:
        if args.q is None: ap.error("threshold needs --q")
        result = threshold(D, args.q, args.strict, args.timeout_ms, args.smt2)
    output = json.dumps(result, indent=2)+"\n"
    if args.output: args.output.write_text(output)
    print(output, end="")


if __name__ == "__main__": main()
