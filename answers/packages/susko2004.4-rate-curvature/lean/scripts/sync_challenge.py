#!/usr/bin/env python3
"""Regenerate the independent Palomar definitions and proof obligations."""
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "palomar" / "RateCurvature"
TARGETS = [
    ("support_curvature_zero_count", "hβ w r hw hr hi j hj T hT", "Theorem 6, distinct zero bound for finite support"),
    ("two_rate_curvature", "hp hp' hβ a b t", "Theorem 1: actual second derivative"),
    ("mass_ratio_eq_odds", "hp a b t", "Theorem 1: exponential odds"),
    ("curvature_nonneg_of_threshold", "h hz", "Theorem 1: nonnegative threshold regime"),
    ("curvature_positive_of_strict_threshold", "h hz", "Theorem 1: strict threshold regime"),
    ("curvature_zero_at_threshold", "h", "Theorem 1: threshold equality"),
    ("discriminant_pos_of_threshold", "ha hb h", "Theorem 1: positive discriminant"),
    ("roots_ordered", "ha hb h", "Theorem 1: positive ordered roots"),
    ("curvature_negative_iff_between", "ha hb h z", "Theorem 1: negative sign"),
    ("curvature_zero_iff_roots", "ha hb h z", "Theorem 1: all zeros"),
    ("curvature_positive_iff_outside", "ha hb h z", "Theorem 1: positive sign"),
    ("zero_rate_curvature", "b β z", "Theorem 1: invariant-atom identity"),
    ("zero_rate_negative_iff", "hb hz β", "Theorem 1: invariant-atom negative sign"),
    ("zero_rate_zero_iff", "hb hz β", "Theorem 1: invariant-atom zero"),
    ("zero_rate_positive_iff", "hb hz β", "Theorem 1: invariant-atom positive sign"),
    ("odds_strictAnti", "hz hδ", "Theorem 1: monotone traversal"),
    ("odds_at_crossing", "h₀ hδ hz", "Theorem 1: exact crossing"),
    ("odds_crossing_iff", "h₀ hδ hz t", "Theorem 1: unique crossing"),
    ("crossing_positive", "hδ hz hzz", "Theorem 1: positive crossing time"),
    ("rational_witness", "", "Theorem 2: normalization and signs"),
    ("rational_witness_values", "", "Theorem 2: exact polynomial and values"),
    ("finite_variance_bound", "w r j hw hsum hr hj", "Lemma 3: finite weighted variance"),
    ("finite_tilted_tail_bound", "w r j hw hsum hj hgap ht", "Theorem 4: concrete tilted tail"),
    ("finite_exponential_tail_certificate", "ha hβ w r j hw hsum hr hj hgap ht hsmall", "Theorem 4: finite-distance certificate"),
    ("finite_eventual_convexity", "ha hβ hδ w r j hw hsum hr hj hgap t ht", "Theorem 4: explicit eventual convexity"),
    ("lattice_finiteMoment", "w a δ k j t", "Theorem 5: actual finite-moment polynomial bridge"),
    ("lattice_curvature_numerator", "w a δ β k t", "Theorem 5: polynomial numerator identity"),
    ("lattice_curvature", "hβ w a δ k j hw t", "Theorem 5: actual second derivative"),
    ("lattice_curvature_signs", "hβ w a δ k j hw t", "Theorem 5: all three signs"),
    ("lattice_zero_polynomial", "hβ w a δ k j hw hzero t", "Theorem 5: zero-polynomial branch"),
    ("latticeCoordinate_injective", "hδ", "Theorem 5: coordinate injectivity"),
    ("lattice_coordinate_at_time", "hδ hx", "Theorem 5: root-to-time inverse"),
    ("lattice_time_at_coordinate", "hδ t", "Theorem 5: time-to-root inverse"),
    ("lattice_positive_time_domain", "hδ", "Theorem 5: positive-time domain"),
    ("lattice_root_time_iff", "hβ hδ hx w a k j hw", "Theorem 5: exact root-time correspondence"),
    ("lattice_curvature_zero_set_finite", "hβ hδ w a k j hw hB", "Theorem 5: finite curvature zero set"),
    ("latticeMomentPolynomial_degree", "w a δ k j M hk", "Theorem 5: moment polynomial degree"),
    ("latticeCurvaturePolynomial_degree", "w a δ β k M hk", "Theorem 5: curvature polynomial degree"),
    ("lattice_curvature_zero_count", "hβ hδ w a k j hw hB T hT", "Theorem 5: distinct curvature zero count"),
]

def definitions():
    text = (ROOT / "RateCurvature" / "Defs.lean").read_text()
    return text.split("noncomputable section\n", 1)[1].rsplit("\nend\n", 1)[0].strip()

def statements():
    out = {}
    for path in (ROOT / "RateCurvature").glob("*.lean"):
        text = path.read_text()
        for match in re.finditer(r"(?m)^theorem (\w+)\b[\s\S]*? := by", text):
            out[match.group(1)] = match.group(0)[:-len(" := by")]
    return out

def render(solution):
    stmts = statements()
    header = "import RateCurvature.Main" if solution else "import Mathlib"
    note = "Proofs by the rate curvature library." if solution else "Independent rate curvature statements."
    parts = [header, "\n/-! " + note + " -/\n", "namespace RateCurvatureChallenge\n\nnoncomputable section\n", definitions(),
             "\nvariable {ι : Type*} [Fintype ι]\n"]
    for name, args, source in TARGETS:
        body = "  exact RateCurvature." + name + (" " + args if args else "") if solution else "  sorry"
        parts.append("/-- " + source + ". -/\n" + stmts[name] + " := by\n" + body)
    parts.append("\nend\nend RateCurvatureChallenge\n")
    return "\n\n".join(parts)

def main():
    OUT.mkdir(parents=True, exist_ok=True)
    for solution in [False, True]:
        name = "Solution" if solution else "Challenge"
        (OUT / (name + ".lean")).write_text(render(solution))
    comparator = {
        "challenge_module": "RateCurvature.Challenge",
        "solution_module": "RateCurvature.Solution",
        "theorem_names": ["RateCurvatureChallenge." + x[0] for x in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    (OUT / "comparator.json").write_text(json.dumps(comparator, indent=2) + "\n")
    audit = ["import RateCurvature.Solution", "\n/-! Kernel axiom audit. -/\n"]
    for name, _, _ in TARGETS:
        audit.append("#print axioms RateCurvature." + name)
        audit.append("#print axioms RateCurvatureChallenge." + name)
    (ROOT / "scripts" / "Audit.lean").write_text("\n".join(audit) + "\n")
    print(f"Regenerated {len(TARGETS)} independent obligations and matching solutions.")

if __name__ == "__main__":
    main()
