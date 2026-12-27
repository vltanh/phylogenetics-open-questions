#!/usr/bin/env python3
"""Check the independent challenge, solution and paper-facing target signatures.

--write regenerates Challenge/Solution from the canonical declaration headers.
The challenge imports Mathlib only and deliberately contains proof holes.
This source audit does not run Lean and cannot certify elaboration or axioms.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["Transition", "Closure", "Gaussian"]
ARGS = {
    "damped_linear": "x",
    "generator_row_bound": "s q u u0 kappa hq hu hu0 hkappa",
    "reset_mass_lower": "lambda pi t u0 hu0",
    "reset_slope_bound": "s q u lambda t u0 kappa hq hu hu0 hkappa",
    "reset_log_time_bound": "s q u lambda pi t u0 kappa hlambda hpi ht hk0 hq hu hu0 hkappa",
    "rate_scaled_bound": "p dp B r t h",
    "column_log_time_bound": "q π p lambda c κ T i hlambda hc hκ hT hsum hq hpos hexit hstart hmean hder",
    "gtr_log_time_bound": "q π p lambda κ T i a hlambda hκ hT hπ hsum hq hbal hexit hstart hder",
    "one_row_compare": "q P R π m T hT hq hm hi hP hR hdiag hbal i j",
    "shorten_four": "P hp hs hd i j d s hd0 hl hh",
    "profile_comparison": "A S p q shift hp hfactor hbound",
    "profile_drift": "μ r u v hr hu hv hdir",
    "product_derivative": "s f d x hf",
    "product_score_bound": "s p d B hp hB hd",
    "product_constant_bound": "s p d B hp hB hd",
    "mixture_score_bound": "s c p d B hc hd",
    "integral_score_bound": "mu p d B hp hd hbound",
    "normalized_score_bound": "p d B hp h",
    "gaussian_radial_bound": "w v h g a C hscore hcoercive herror",
    "gaussian_norm_bound": "w v h g b C hscore hop herror",
    "scalar_contour_bound": "a b C r n d ha hb hr hn hcut hd hnorm",
    "gaussian_thresholds": "w v h g a b C M ha hb hC hM hscore hcoercive hop herror hcut",
    "posterior_tail_certificate": "v h g a b C ha hb hC hscore hcoercive hop herror",
}


def targets():
    result = []
    for module in MODULES:
        text = without_comments((ROOT / "GTRScore" / f"{module}.lean").read_text())
        found = list(re.finditer(r"^theorem (\w+)(.*?)(?= := by\n)", text, re.M | re.S))
        result.extend((m.group(1), m.group(0)) for m in found)
    if {name for name, _ in result} != set(ARGS):
        raise AssertionError("Target list differs from canonical theorem declarations")
    return result


def definitions():
    text = (ROOT / "GTRScore" / "Defs.lean").read_text()
    start, end = "-- BEGIN SHARED DEFINITIONS", "-- END SHARED DEFINITIONS"
    return text[text.index(start):text.index(end) + len(end)]


def generate(solution):
    header = "import GTRScore.Main" if solution else "import Mathlib"
    preamble = "\n\nnoncomputable section\nopen scoped BigOperators RealInnerProductSpace\nopen MeasureTheory\n\nnamespace GTRScoreChallenge\n\n"
    result = header + preamble + definitions() + "\n\n"
    for name, signature in targets():
        proof = f"exact GTRScore.{name} {ARGS[name]}" if solution else "sorry"
        result += signature + " := by\n  " + proof + "\n\n"
    return result + "end GTRScoreChallenge\n"


def without_comments(text):
    # All package block comments are nonnested documentation comments.
    return re.sub(r"--[^\n]*|/\-.*?\-/", "", text, flags=re.S)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    package = ROOT / "palomar" / "GTRScore"
    package.mkdir(parents=True, exist_ok=True)
    for name, solution in [("Challenge", False), ("Solution", True)]:
        path = package / f"{name}.lean"
        expected = generate(solution)
        if args.write:
            path.write_text(expected)
        if path.read_text() != expected:
            raise AssertionError(f"Definitions, statement, or wrapper drift in {path.name}")
    for path in ROOT.rglob("*.lean"):
        if ".lake" in path.parts or path.name == "Challenge.lean":
            continue
        code = without_comments(path.read_text())
        if re.search(r"\b(sorry|admit|axiom|unsafe)\b", code):
            raise AssertionError(f"Admission or custom axiom in {path}")
    comparator = package / "comparator.json"
    if comparator.exists():
        expected_names = [f"GTRScoreChallenge.{name}" for name, _ in targets()]
        if json.loads(comparator.read_text())["theorem_names"] != expected_names:
            raise AssertionError("Comparator target drift")
    print(f"PASS: {len(targets())} exact independent statement/definition matches; no admissions/custom axioms outside Challenge")
