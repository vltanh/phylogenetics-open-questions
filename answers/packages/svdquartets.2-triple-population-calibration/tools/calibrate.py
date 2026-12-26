#!/usr/bin/env python3
"""Optimization-free JC/constant-population calibration from retained full sites.

All moment computations and model-image checks use Fraction. Decimal outputs are
numerical approximations, not rigorous rounded enclosures. No clipping is used.
"""
from __future__ import annotations
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path


def pair_feature(a: str, b: str) -> Q:
    return Q(1) if a == b else Q(-1, 3)


def third_feature(a: str, b: str, c: str) -> Q:
    if a == b == c:
        return Q(1)
    return Q(-1, 3) if len({a, b, c}) == 2 else Q(1, 3)


def feasible(x: Q, z: Q, y: Q) -> bool:
    return (0 < z <= x < 1 and y > 0 and y*y < x*z*z
            and 4*x*x*z*z <= y*y*(1+x)*(1+x))


def dec(q: Q) -> Decimal:
    return Decimal(q.numerator) / Decimal(q.denominator)


def inverse(x: Q, z: Q, y: Q) -> dict:
    if not feasible(x, z, y):
        raise ValueError("moments lie outside the exact clock/common-population image")
    R = y*y/(x*z*z)
    with localcontext() as ctx:
        ctx.prec = 70
        d = (1-dec(R)).sqrt()
        a = (1-d)/(1+d)
        c = 2*a/(1-a)
        s = -(dec(x)/a).ln()/2
        t = -(dec(z)/a).ln()/2
        return {"ratio_exact": str(R), "attenuation_approx": str(a),
                "coalescence_rate_eigen_units_approx": str(c),
                "theta_4Ne_mu_approx": str(Decimal(3)/(2*c)),
                "cherry_time_eigen_units_approx": str(s),
                "root_time_eigen_units_approx": str(t),
                "cherry_time_expected_substitutions_approx": str(s*Decimal(3)/4),
                "root_time_expected_substitutions_approx": str(t*Decimal(3)/4)}


def ratio_box(x: Q, z: Q, y: Q, eps: Q) -> dict:
    if eps < 0:
        raise ValueError("epsilon must be nonnegative")
    xL, xU, zL, zU, yL, yU = x-eps, x+eps, z-eps, z+eps, y-eps, y+eps
    if xL <= 0 or zL <= 0 or yL < 0:
        return {"available": False, "reason": "box reaches nonpositive pair or negative third moments"}
    return {"available": True, "lower_exact": str(yL*yL/(xU*zU*zU)),
            "upper_exact": str(yU*yU/(xL*zL*zL)),
            "meaning": "guaranteed if all three true moments lie in the supplied box"}


def read_fasta(path: Path) -> dict[str, str]:
    records: dict[str, str] = {}
    current = None
    for line in path.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        if line.startswith(">"):
            current = line[1:].strip()
            if not current or current in records:
                raise ValueError("empty or duplicate FASTA taxon name")
            records[current] = ""
        else:
            if current is None:
                raise ValueError("sequence precedes first FASTA header")
            records[current] += line.upper()
    if len(records) < 3:
        raise ValueError("at least three taxa are required")
    lengths = {len(s) for s in records.values()}
    if len(lengths) != 1 or 0 in lengths:
        raise ValueError("FASTA must be a nonempty alignment")
    if any(set(s)-set("ACGT") for s in records.values()):
        raise ValueError("this model accepts ACGT only; missing/ambiguous sites need an observation model")
    return records


def estimate(records: dict[str, str], triple: list[str], eps: Q | None = None) -> dict:
    if len(triple) != 3 or len(set(triple)) != 3 or any(t not in records for t in triple):
        raise ValueError("calibration triple must name three distinct observed taxa")
    n = len(next(iter(records.values())))
    pairs = {tuple(sorted((a,b))): sum((pair_feature(i,j) for i,j in zip(records[a],records[b])),Q(0))/n
             for a,b in combinations(records,2)}
    a,b,c = triple
    triple_pairs = [(a,b),(a,c),(b,c)]
    triple_pairs.sort(key=lambda p:pairs[tuple(sorted(p))], reverse=True)
    cherry = triple_pairs[0]
    x = pairs[tuple(sorted(cherry))]
    cross = [pairs[tuple(sorted(p))] for p in triple_pairs[1:]]
    z = sum(cross,Q(0))/2
    y = sum((third_feature(i,j,k) for i,j,k in zip(records[a],records[b],records[c])),Q(0))/n
    result = {"sites": n, "calibration_triple": triple, "empirical_cherry": list(cherry),
              "x_exact": str(x), "z_symmetrized_exact": str(z), "y_exact": str(y),
              "cross_pair_difference_exact": str(cross[0]-cross[1]),
              "exact_clock_pair_symmetry": cross[0] == cross[1],
              "symmetrized_moments_feasible": feasible(x,z,y),
              "assumptions": "all sites retained; clock JC69; one common ancestral population parameter",
              "scope": "plug-in estimates; no ML optimality or finite-sample coverage claim"}
    if eps is not None:
        result["ratio_box"] = ratio_box(x,z,y,eps)
    if not feasible(x,z,y):
        result["status"] = "infeasible empirical moments; increase data or inspect model fit; no clipping performed"
        return result
    result.update(inverse(x,z,y))
    with localcontext() as ctx:
        ctx.prec = 70
        A = Decimal(result["attenuation_approx"])
        times = []
        for (i,j), q in sorted(pairs.items()):
            item = {"taxa": [i,j], "pair_moment_exact": str(q)}
            if q <= 0 or dec(q) > A:
                item["status"] = "infeasible for fitted population parameter"
            else:
                item["mrca_time_eigen_units_approx"] = str(-(dec(q)/A).ln()/2)
            times.append(item)
        result["pair_times"] = times
    result["status"] = "computed; empirical symmetry and feasibility diagnostics retained"
    return result


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--fasta", type=Path)
    p.add_argument("--triple", help="three comma-separated FASTA names")
    p.add_argument("--moments", nargs=3, metavar=("X","Z","Y"), help="exact decimal or rational moments")
    p.add_argument("--epsilon", type=Q, help="user-supplied deterministic moment error bound")
    args = p.parse_args()
    try:
        if args.moments:
            if args.fasta or args.triple:
                p.error("choose either --moments or --fasta/--triple")
            x,z,y = map(Q,args.moments)
            result = inverse(x,z,y)
            if args.epsilon is not None:
                result["ratio_box"] = ratio_box(x,z,y,args.epsilon)
        else:
            if not args.fasta or not args.triple:
                p.error("supply --moments or both --fasta and --triple")
            result = estimate(read_fasta(args.fasta),args.triple.split(","),args.epsilon)
    except ValueError as e:
        p.error(str(e))
    print(json.dumps(result,indent=2))


if __name__ == "__main__":
    main()
