#!/usr/bin/env python3
"""Background-calibrated inference from two reserved observations per retained word.

This is an exact-arithmetic reference estimator.  JSON inputs contain an alphabet,
a background distribution, and an integer joint-count matrix.  The optional
product-background mode infers that distribution under shared letter marginals.
Confidence radii are supplied only on explicit --iid-confidence request; that
option assumes independent retained records and a correctly specified model.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
import json
import math
from pathlib import Path

DNA_PAIRS = [a + b for a in "ACGT" for b in "ACGT"]


def infer_product_background(weights, symbols=DNA_PAIRS):
    """Infer product background from first-probe letter margins.

    Population validity requires the homologous and background pair laws to
    share both letter margins. This is not valid for arbitrary class-specific
    composition shifts.
    """
    if set(symbols) != set(DNA_PAIRS):
        raise ValueError("product-background mode currently requires the 16 ordered DNA pairs")
    n = sum(weights.values(), F(0))
    if n <= 0:
        raise ValueError("no retained observations")
    first = {x: sum((v for (a,b),v in weights.items() if a==x),F(0))/n for x in symbols}
    rows = {a: sum((first[a+b] for b in "ACGT"),F(0)) for a in "ACGT"}
    cols = {b: sum((first[a+b] for a in "ACGT"),F(0)) for b in "ACGT"}
    return {a+b:rows[a]*cols[b] for a in "ACGT" for b in "ACGT"}


def calibrate(weights, background, anchor):
    """Return exact moments and estimates, accepting any nonnegative rational weights."""
    symbols = tuple(background)
    if not symbols or any(v < 0 for v in background.values()) or sum(background.values()) != 1:
        raise ValueError("background must be a probability law")
    if not set(anchor) <= set(symbols):
        raise ValueError("unknown anchor symbol")
    if any(v < 0 for v in weights.values()):
        raise ValueError("negative weight")
    if any(x not in background or y not in background for x, y in weights):
        raise ValueError("observation outside the alphabet")
    total = sum(weights.values(), F(0))
    if total <= 0:
        raise ValueError("no retained observations")
    first = {x: sum((v for (a, b), v in weights.items() if a == x), F(0)) / total for x in symbols}
    second = {x: sum((v for (a, b), v in weights.items() if b == x), F(0)) / total for x in symbols}
    qa = sum((background[x] for x in anchor), F(0))
    ma = sum((second[x] for x in anchor), F(0))
    first_a = sum((first[x] for x in anchor), F(0))
    ca = sum((v for (x, y), v in weights.items() if x in anchor and y in anchor), F(0)) / total
    contrast = ma - qa
    if contrast == 0:
        raise ValueError("zero observed anchor contrast; choose another anchor or collect more data")
    cross = {x: sum((v for (a, b), v in weights.items() if a == x and b in anchor), F(0)) / total
             for x in symbols}
    law = {x: (cross[x] - qa * first[x]) / contrast for x in symbols}
    centered = ca - qa * (first_a + ma) + qa * qa
    signal = None if centered == 0 else (first_a - qa) * (ma - qa) / centered
    return {"total": total, "first": first, "second": second, "cross": cross,
            "anchor_background": qa, "anchor_first": first_a, "anchor_second": ma,
            "anchor_joint": ca, "contrast": contrast, "law": law,
            "signal_fraction": signal,
            "physical_law": sum(law.values()) == 1 and all(0 <= v <= 1 for v in law.values()),
            "physical_fraction": signal is not None and 0 < signal <= 1}


def render(result, anchor, iid_delta=None, stats=None, inferred_background=False):
    def both(x):
        return None if x is None else {"exact": str(x), "decimal": float(x)}
    law = result["law"]
    answer = {"status": "empirical estimate; conditional model assumptions required",
              "retained_records": both(result["total"]),
              "anchor": list(anchor),
              "background_anchor_probability": both(result["anchor_background"]),
              "observed_anchor_contrast": both(result["contrast"]),
              "homologous_law_estimate": {x: both(v) for x, v in law.items()},
              "selected_homology_fraction_estimate": both(result["signal_fraction"]),
              "physical_probability_law": result["physical_law"],
              "physical_selected_fraction": result["physical_fraction"],
              "probe_marginal_max_disagreement": both(max(abs(result["first"][x] - result["second"][x])
                                                          for x in law)),
              "intervals": None}
    answer["background_mode"] = ("inferred product; identical class-conditional letter margins required"
                                  if inferred_background else "provided known background")
    if set(law) == set(DNA_PAIRS):
        match = sum((law[a+a] for a in "ACGT"), F(0))
        answer["homologous_match_probability_estimate"] = both(match)
        answer["conditional_JC_distance"] = (-0.75 * math.log(float((4*match-1)/3))
                                               if F(1,4) < match <= 1 else None)
        answer["JC_scope"] = "JC distance uses a homogeneous uniform-composition substitution model."
    if iid_delta is not None:
        if not 0 < iid_delta < 1:
            raise ValueError("iid confidence failure probability must be in (0,1)")
        n = result["total"]
        if n.denominator != 1:
            raise ValueError("iid confidence requires integer record counts")
        stat_count = (stats if stats is not None else 2 * len(law) + 3) + (8 if inferred_background else 0)
        eps = math.sqrt(math.log(2 * stat_count / iid_delta) / (2 * int(n)))
        background_radius = 2 * len(anchor) * eps if inferred_background else 0
        radius = ((3 * eps + background_radius) if inferred_background else
                  (2 + float(result["anchor_background"])) * eps) / abs(float(result["contrast"]))
        answer["intervals"] = {
            "assumption": "Independent retained records; same homogeneous signal law; provided background or valid common-margin product background; selector cannot inspect reserved coordinates.",
            "failure_probability": iid_delta,
            "simultaneous_bounded_statistics": stat_count,
            "moment_radius": eps,
            "background_anchor_radius": background_radius,
            "each_cell_radius": radius,
            "known_limitation": "These radii do not apply automatically to overlapping windows of one genome pair."}
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--anchor", default="match", help="match, auto, or comma-separated symbols; fixed anchors should be chosen before reading data")
    parser.add_argument("--iid-confidence", type=float, metavar="DELTA")
    parser.add_argument("--infer-product-background", action="store_true",
                        help="infer DNA product background from observed first-probe margins; requires shared margins across latent classes")
    args = parser.parse_args()
    obj = json.loads(args.input.read_text())
    alphabet = obj.get("alphabet", DNA_PAIRS)
    background = {x: F(str(obj.get("background", {}).get(x, F(1, len(alphabet))))) for x in alphabet}
    weights = {}
    for row in obj["counts"]:
        x, y, count = row
        if not isinstance(count, int) or isinstance(count, bool) or count < 0:
            raise ValueError("count entries must be nonnegative integers")
        weights[x, y] = weights.get((x, y), F(0)) + count
    if args.infer_product_background:
        background = infer_product_background(weights, alphabet)
    stat_count = None
    if args.anchor == "match":
        if set(alphabet) != set(DNA_PAIRS):
            raise ValueError("match anchor requires the 16 ordered DNA pairs")
        anchor = tuple(a+a for a in "ACGT")
    elif args.anchor == "auto":
        n = sum(weights.values())
        if not n:
            raise ValueError("no retained observations")
        second = {x: sum(v for (a, b), v in weights.items() if b == x) / n for x in alphabet}
        anchor = (max(alphabet, key=lambda x: abs(second[x] - background[x])),)
        stat_count = len(alphabet)**2 + 2 * len(alphabet)
    else:
        anchor = tuple(dict.fromkeys(args.anchor.split(",")))
    result = calibrate(weights, background, anchor)
    print(json.dumps(render(result, anchor, args.iid_confidence, stat_count, args.infer_product_background), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
