#!/usr/bin/env python3
"""Exact timed-path certificates for the separate convex-extension working note.

This checker constructs a literal polygonal path through valid tree orthants.
Its output is independently checked in rational arithmetic. It is NOT
part of the Lean submission (the Lean sources are uncompiled drafts).

Usage:
  python3 dual_schedule.py example.json dual.json
where dual.json has {"lambda": {left_id: rational}, "mu": {right_id: rational}}.
Parameters cover exactly the nonfree coordinates described by certified_bounds.py.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from certified_bounds import decimal_exact, prepare, rational, sqrt_bracket


def timed_path(problem, dual, digits=20):
    # The dual schedule does not depend on a supplied Owen--Provan support path.
    base_problem = {k: v for k, v in problem.items() if k != "support"}
    p = prepare(base_problem)
    lam = {k: rational(v) for k, v in dual.get("lambda", {}).items()}
    mu = {k: rational(v) for k, v in dual.get("mu", {}).items()}
    if set(lam) != set(p.left) or set(mu) != set(p.right):
        raise ValueError("Dual parameters must cover exactly the nonfree coordinates")
    if any(v < 0 for v in list(lam.values()) + list(mu.values())):
        raise ValueError("Dual parameters must be nonnegative")
    for i, a in p.left.items():
        for j, b in p.right.items():
            if not p.compatible(a.mask, b.mask) and 4 * lam[i] * mu[j] < 1:
                raise ValueError("An incompatible pair violates 4*lambda*mu >= 1")
    death = {i: 1 / (1 + 2 * v) for i, v in lam.items()}
    birth = {j: 2 * v / (1 + 2 * v) for j, v in mu.items()}
    times = sorted({Fraction(0), Fraction(1), *death.values(), *birth.values()})
    bits = {t: 1 << i for i, t in enumerate(problem["taxa"])}

    def lengths(rows):
        out = {}
        for e in rows:
            mask = sum(bits[t] for t in e["side"])
            if p.mode == "unrooted":
                mask = min(mask, p.full ^ mask)
            out[mask] = rational(e["length"])
        return out

    left, right = lengths(problem["left"]), lengths(problem["right"])
    moving = {e.mask for e in p.left.values()} | {e.mask for e in p.right.values()}
    free = (set(left) | set(right)) - moving
    all_masks = sorted(set(left) | set(right))

    def point(t):
        x = {m: Fraction(0) for m in all_masks}
        for m in free:
            x[m] = (1 - t) * left.get(m, 0) + t * right.get(m, 0)
        for i, a in p.left.items():
            x[a.mask] = a.length * max(1 - t / death[i], 0)
        for j, b in p.right.items():
            x[b.mask] = b.length * max((t - birth[j]) / (1 - birth[j]), 0)
        return x

    points = [point(t) for t in times]
    if any(points[0][m] != left.get(m, 0) or points[-1][m] != right.get(m, 0)
           for m in all_masks):
        raise AssertionError("Constructed path has incorrect endpoints")
    energy = Fraction(0)
    length_lo = length_hi = Fraction(0)
    segments = []
    for t, s, x, y in zip(times, times[1:], points, points[1:]):
        if not t < s:
            raise AssertionError("Breakpoints must be strictly increasing")
        active = [m for m in all_masks if x[m] or y[m]]
        if any(x[m] < 0 or y[m] < 0 for m in all_masks):
            raise AssertionError("Negative tree coordinate")
        if any(not p.compatible(a, b) for a, b in combinations(active, 2)):
            raise AssertionError("A path segment leaves the compatible orthant complex")
        d2 = sum(((x[m] - y[m]) ** 2 for m in all_masks), Fraction(0))
        energy += d2 / (s - t)
        lo, hi = sqrt_bracket(d2, digits)
        length_lo += lo
        length_hi += hi
        segments.append({"time_start": str(t), "time_end": str(s),
                         "squared_length": str(d2)})
    primal_baseline = p.free_squared + sum((e.length ** 2 for e in p.left.values()), Fraction(0))
    primal_baseline += sum((e.length ** 2 for e in p.right.values()), Fraction(0))
    objective = sum((p.left[i].length ** 2 * v for i, v in lam.items()), Fraction(0))
    objective += sum((p.right[j].length ** 2 * v for j, v in mu.items()), Fraction(0))
    if energy != primal_baseline + 2 * objective:
        raise AssertionError("Timed-path energy does not equal baseline + twice dual objective")
    energy_bound = sqrt_bracket(energy, digits)[1]
    return {
        "dual_objective": str(objective),
        "baseline_squared": str(primal_baseline),
        "path_energy": str(energy),
        "distance_upper": decimal_exact(min(length_hi, energy_bound), digits),
        "path_length_lower": decimal_exact(length_lo, digits),
        "path_length_upper": decimal_exact(length_hi, digits),
        "energy_sqrt_upper": decimal_exact(energy_bound, digits),
        "segments": segments,
        "vertices": [{"time": str(t), "coordinates": {str(m): str(x[m]) for m in all_masks}}
                     for t, x in zip(times, points)],
        "coordinate_key": {str(m): [t for t, bit in bits.items() if m & bit] for m in all_masks},
    }


def self_check():
    from check_certificates import dec, random_tree, reference_distance
    from decimal import Decimal, localcontext
    import random
    rng = random.Random(240011)
    checked = 0
    with localcontext() as ctx:
        ctx.prec = 90
        for mode, n in [("unrooted", 6), ("rooted", 5)]:
            taxa = [str(i) for i in range(n)]
            for _ in range(30):
                problem = {"taxa": taxa, "mode": mode,
                           "left": random_tree(taxa, mode, rng, "l"),
                           "right": random_tree(taxa, mode, rng, "r")}
                p = prepare(problem)
                # Choose arbitrary positive left multipliers. The smallest
                # feasible right multipliers follow by taking neighboring maxima.
                lam = {i: Fraction(rng.randint(1, 9), rng.randint(1, 9)) for i in p.left}
                mu = {j: max((1 / (4 * lam[i]) for i in p.left
                              if not p.compatible(p.left[i].mask, p.right[j].mask)),
                             default=Fraction(0)) for j in p.right}
                cert = timed_path(problem, {"lambda": lam, "mu": mu}, 30)
                assert reference_distance(problem) <= Decimal(cert["distance_upper"]) + Decimal("1e-70")
                assert dec(cert["path_energy"]) >= 0
                checked += 1
        example = json.loads((Path(__file__).with_name("example.json")).read_text())
        # The independent factors switch at times 1/3 and 3/4. Their speeds
        # remain 3 and 4 throughout, giving constant total speed 5 and energy 25.
        cert = timed_path(example, {"lambda": {"ab": "1", "de": "1/6"},
                                   "mu": {"ac": "1/4", "df": "3/2"}})
        assert cert["path_energy"] == "25"
        assert cert["distance_upper"] == "5.00000000000000000000"
        try:
            timed_path(example, {"lambda": {"ab": "0", "de": "0"},
                                 "mu": {"ac": "0", "df": "0"}})
        except ValueError:
            pass
        else:
            raise AssertionError("Infeasible dual was accepted")
    print(f"PASS: {checked} exact dual paths, exact two-factor optimum, invalid-dual rejection.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=Path)
    parser.add_argument("dual", nargs="?", type=Path)
    parser.add_argument("--digits", type=int, default=20)
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    if args.self_check:
        self_check()
        return
    if args.input is None or args.dual is None:
        parser.error("input and dual JSON files are required")
    try:
        result = timed_path(json.loads(args.input.read_text()), json.loads(args.dual.read_text()), args.digits)
        print(json.dumps(result, indent=2))
    except (ValueError, TypeError, KeyError, OSError) as exc:
        parser.exit(2, f"Invalid input: {exc}\n")


if __name__ == "__main__":
    main()
