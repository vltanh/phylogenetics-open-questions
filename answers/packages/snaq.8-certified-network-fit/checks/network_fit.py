#!/usr/bin/env python3
"""Exact fixed-horizon quartet-CF evidence. No independence between rows is assumed.

The CLI exactly profiles fixed four-cycle orders, tree rays, or a finite list of
fully specified CF tables. The network grid evaluates all rooted binary candidates
up to a hybridization cap using shared branch and inheritance coordinates.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from math import factorial
from pathlib import Path


def as_text(value):
    """Serialize exact rational bounds even for high-degree grid products."""
    from decimal import Decimal
    a = str(Decimal(value.numerator))
    return a if value.denominator == 1 else a + "/" + str(Decimal(value.denominator))


def rational(x):
    if isinstance(x, bool) or isinstance(x, float):
        raise ValueError("Use integers or strings encoding rational values.")
    return Fraction(x)


def validate_counts(c):
    if len(c) != 3 or any(type(x) is not int or x < 0 for x in c):
        raise ValueError("Each row needs three nonnegative integer counts.")
    return tuple(c)


def probability_vector(p):
    p = tuple(rational(x) for x in p)
    if len(p) != 3 or any(x <= 0 for x in p) or sum(p) != 1:
        raise ValueError("Candidate CF vectors must be strictly positive and sum to one.")
    return p


def likelihood(c, p):
    return p[0] ** c[0] * p[1] ** c[1] * p[2] ** c[2]


def universal(c):
    """Probability of one ordered word under the uniform Dirichlet mixture."""
    return Fraction(2 * factorial(c[0]) * factorial(c[1]) * factorial(c[2]),
                    factorial(sum(c) + 2))


def ray_envelope(c, major):
    if major not in (0, 1, 2):
        raise ValueError("The major category must be 0, 1, or 2.")
    n = sum(c)
    s = max(Fraction(1, 3), Fraction(c[major], n)) if n else Fraction(1, 3)
    p = [(1 - s) / 2] * 3
    p[major] = s
    return likelihood(c, p), s


def tree_envelope(c):
    rows = [ray_envelope(c, j) for j in range(3)]
    value = max(x[0] for x in rows)
    return value, [j for j, x in enumerate(rows) if x[0] == value]


def saturated_envelope(c):
    n = sum(c)
    fitted = [Fraction(x, n) for x in c] if n else [Fraction(1, 3)] * 3
    # max with the numerator makes the no-power certificate completely explicit.
    return max(likelihood(c, fitted), universal(c))


def cycle_envelope(c, nondisplayed):
    """Exact supremum over the full positive four-cycle model of a fixed order.

    The returned maximum is in the closed wedge p[j] <= p[k] for k != j.
    It need not be attained at finite positive network parameters.
    """
    if type(nondisplayed) is not int or nondisplayed not in (0, 1, 2):
        raise ValueError("The prespecified nondisplayed category must be 0, 1, or 2.")
    j = nondisplayed
    k, ell = sorted((i for i in range(3) if i != j), key=lambda i: (c[i], i))
    a, b, d = c[j], c[k], c[ell]
    n = a + b + d
    if n == 0:
        p, case = [Fraction(1, 3)] * 3, "empty"
    elif a <= b:
        p, case = [Fraction(x, n) for x in c], "empirical"
    elif a + b <= 2 * d:
        p = [Fraction(0)] * 3
        p[j] = p[k] = Fraction(a + b, 2 * n)
        p[ell] = Fraction(d, n)
        case = "pair_pool"
    else:
        p, case = [Fraction(1, 3)] * 3, "all_pool"
    return likelihood(c, p), tuple(p), case


def cycle_recover(p, nondisplayed, inheritance=None):
    """One or every prescribed-inheritance realization of a strict cycle wedge.

    Internal edge exponentials x,y lie in (0,1). Pendant and hybrid-edge lengths
    that do not enter this four-taxon CF map are outside this numerical chart.
    """
    p = probability_vector(p)
    if type(nondisplayed) is not int or nondisplayed not in (0, 1, 2):
        raise ValueError("The nondisplayed category must be 0, 1, or 2.")
    k, ell = (i for i in range(3) if i != nondisplayed)
    a, b = p[k] - p[nondisplayed], p[ell] - p[nondisplayed]
    if not a > 0 or not b > 0:
        raise ValueError("Finite positive four-cycle parameters require both strict CF contrasts.")
    g = (b + 1 - a) / 2 if inheritance is None else rational(inheritance)
    if not b < g < 1 - a:
        raise ValueError("Inheritance must lie in the complete open fibre interval (B, 1-A).")
    return g, 1 - a / (1 - g), 1 - b / g


def evaluate(payload):
    if payload.get("mode") == "network_grid":
        from network_grid import evaluate as evaluate_grid
        return evaluate_grid(payload)
    rows = payload.get("rows", [])
    if not rows:
        raise ValueError("Provide a nonempty, prespecified quartet universe in rows.")
    names = [r["name"] for r in rows]
    if len(names) != len(set(names)):
        raise ValueError("Quartet row names must be distinct.")
    counts = [validate_counts(r["counts"]) for r in rows]
    weights = [rational(r.get("weight", Fraction(1, len(rows)))) for r in rows]
    if any(x < 0 for x in weights) or sum(weights) != 1:
        raise ValueError("Prespecified weights must be nonnegative and sum exactly to one.")
    alpha = rational(payload.get("alpha", "1/20"))
    if not 0 < alpha < 1:
        raise ValueError("alpha must be chosen in advance and lie in (0, 1).")
    numerators = [universal(c) for c in counts]
    mode = payload["mode"]
    output = {
        "mode": mode,
        "alpha": as_text(alpha),
        "threshold": as_text(1 / alpha),
        "fixed_horizon_only": True,
        "assumptions": "Correct CFs; independent identically distributed whole loci; rows, weights, supplied major/nondisplayed categories and finite candidate tables fixed before test loci or chosen on independent training loci.",
    }
    if mode == "finite_models":
        models = payload.get("models", [])
        if not models:
            raise ValueError("The finite null must contain at least one numerical CF table.")
        scores = []
        for model in models:
            if set(model["cfs"]) != set(names):
                raise ValueError("Each candidate must provide exactly the fixed row universe.")
            p = [probability_vector(model["cfs"][name]) for name in names]
            components = [a / likelihood(c, v) for a, c, v in zip(numerators, counts, p)]
            score = sum(w * e for w, e in zip(weights, components))
            scores.append((model["name"], score))
        e = min(v for _, v in scores)
        output["model_evidence"] = {name: as_text(v) for name, v in scores}
        output["null_scope"] = "Exactly the supplied fixed numerical CF tables; not the associated continuous topology classes."
    elif mode in {"tree_rays", "four_cycles", "saturated"}:
        details = []
        e = Fraction(0)
        for row, c, w, a in zip(rows, counts, weights, numerators):
            if mode == "saturated":
                u = saturated_envelope(c)
                detail = {"name": row["name"], "no_power": True}
            elif mode == "four_cycles":
                if "nondisplayed" not in row:
                    raise ValueError("four_cycles requires a prespecified nondisplayed category in every row.")
                u, fitted, case = cycle_envelope(c, row["nondisplayed"])
                detail = {"name": row["name"], "nondisplayed": row["nondisplayed"],
                          "fitted_cfs_in_closure": [as_text(x) for x in fitted],
                          "pooling_case": case,
                          "positive_parameter_attainment": all(fitted[row["nondisplayed"]] < fitted[i]
                              for i in range(3) if i != row["nondisplayed"]) and fitted[row["nondisplayed"]] > 0}
            elif "major" in row:
                u, s = ray_envelope(c, row["major"])
                detail = {"name": row["name"], "major": row["major"], "fitted_major_cf": as_text(s)}
            else:
                u, majors = tree_envelope(c)
                detail = {"name": row["name"], "maximizing_major_categories": majors}
            component = a / u
            e += w * component
            detail.update(numerator=as_text(a), likelihood_envelope=as_text(u), evidence=as_text(component))
            details.append(detail)
        output["rows"] = details
        output["null_scope"] = {
            "tree_rays": "Independent rowwise tree rays; contains the shared-branch-length tree model, and may be larger.",
            "four_cycles": "Complete continuous four-taxon four-cycle CF models with prespecified cyclic orders. Multiple rows use a conservative relaxation of shared network parameters.",
            "saturated": "Full-simplex row relaxation: evidence is at most one and cannot reject.",
        }[mode]
    else:
        raise ValueError("mode must be finite_models, tree_rays, four_cycles, saturated, or network_grid.")
    output["evidence"] = as_text(e)
    output["conservative_p_bound"] = as_text(min(Fraction(1), 1 / e)) if e else "1"
    output["reject"] = e >= 1 / alpha
    output["not_covered"] = "Optional stopping, informative missingness, gene-tree error, unrestricted continuous network fitting, and interpreting rejection alone as a reticulation count."
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(evaluate(json.loads(args.input.read_text())), indent=2))


if __name__ == "__main__":
    main()
