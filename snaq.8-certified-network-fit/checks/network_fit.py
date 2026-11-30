#!/usr/bin/env python3
"""Exact fixed-horizon quartet-CF evidence. No independence between rows is assumed.

The CLI tests either a fixed finite list of *fully specified* CF tables, or the
rowwise tree-ray relaxation. It is not a continuous network-parameter optimizer.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from math import factorial
from pathlib import Path


def rational(x):
    if isinstance(x, bool) or isinstance(x, float):
        raise ValueError("Use integer or string rational values, not floating point values.")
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


def evaluate(payload):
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
        "alpha": str(alpha),
        "threshold": str(1 / alpha),
        "fixed_horizon_only": True,
        "assumptions": "Correct CFs; independent identically distributed whole loci; rows, weights, supplied major categories and finite candidate tables fixed before test loci or chosen on independent training loci.",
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
        output["model_evidence"] = {name: str(v) for name, v in scores}
        output["null_scope"] = "Exactly the supplied fixed numerical CF tables; not the associated continuous topology classes."
    elif mode in {"tree_rays", "saturated"}:
        details = []
        e = Fraction(0)
        for row, c, w, a in zip(rows, counts, weights, numerators):
            if mode == "saturated":
                u = saturated_envelope(c)
                detail = {"name": row["name"], "no_power": True}
            elif "major" in row:
                u, s = ray_envelope(c, row["major"])
                detail = {"name": row["name"], "major": row["major"], "fitted_major_cf": str(s)}
            else:
                u, majors = tree_envelope(c)
                detail = {"name": row["name"], "maximizing_major_categories": majors}
            component = a / u
            e += w * component
            detail.update(numerator=str(a), likelihood_envelope=str(u), evidence=str(component))
            details.append(detail)
        output["rows"] = details
        output["null_scope"] = ("Independent rowwise tree rays; contains the shared-branch-length tree model, and may be larger."
                                if mode == "tree_rays" else "Full-simplex row relaxation: evidence is at most one and cannot reject.")
    else:
        raise ValueError("mode must be finite_models, tree_rays, or saturated.")
    output["evidence"] = str(e)
    output["conservative_p_bound"] = str(min(Fraction(1), 1 / e)) if e else "1"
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
