#!/usr/bin/env python3
"""Generate or check the independent Challenge and matching Solution statements."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("product_le_chain", "hf hm t", "Lemma 2.1, inequality"),
    ("product_eq_chain_iff", "hf hm t", "Lemma 2.1, equality cases"),
    ("factor_pos", "k hk", "Lemma 2.2, positivity"),
    ("factor_strict", "a b ha hab", "Lemma 2.2, monotonicity"),
    ("likelihood_ratio", "t", "Theorem 2.3, likelihood identity"),
    ("likelihood_le_envelope", "t", "Theorem 2.3, sharp upper bound"),
    ("likelihood_eq_envelope_iff", "t", "Theorem 2.3, equality classification"),
    ("envelope_formula", "N", "Theorem 2.3, closed envelope"),
    ("yule_caterpillar_formula", "t ht", "Theorem 2.3, one-topology caterpillar mass"),
    ("triangle_identity", "N", "Theorem 2.3, triangular exponent"),
    ("envelope_explicit_lower", "N", "Theorem 2.3, explicit lower bound"),
    ("rejection_upper", "L hM x hx hc", "Theorem 3.1, optimality"),
    ("rejection_attained", "L hM hb", "Theorem 3.1, attainment"),
    ("correction_success", "L hc", "Theorem 3.1, success probability"),
    ("accepted_standard", "L x y", "Equation (3.2), standard independence-MH acceptance"),
    ("mh_rows", "L x", "Proposition 3.2, stochastic kernel"),
    ("mh_stationary", "L y", "Proposition 3.2, stationarity"),
    ("mh_at_max", "L hM hb x hx", "Proposition 3.2, exact maximizing row"),
    ("mh_law_at_max", "L hM hb x hx t", "Proposition 3.2, exact law at every time"),
    ("mixture_tv", "L x hc", "Theorem 3.3, finite total-variation identity"),
    ("mh_tv_at_max", "L hM hb x hx t", "Theorem 3.3, exact total variation"),
    ("importance_lower", "L x hx", "Proposition 3.4, one-state second moment"),
    ("importance_maxset_lower", "L C hC", "Proposition 3.4, maximizing-set second moment"),
    ("model_envelope", "L N H", "Theorem 2.3, explicit labelled-model interface"),
    ("model_optimal_rejection", "L N H", "Theorem 3.1, Haar-to-Yule specialization"),
    ("model_mh_caterpillar", "L N H x hx t", "Theorem 3.3, Haar-to-Yule specialization"),
    ("model_importance_lower", "L N H", "Proposition 3.4, Haar-to-Yule second moment"),
    ("model_importance_explicit", "L N H", "Proposition 3.4, explicit growth bound"),
    ("model_all_caterpillar_importance", "L N H C hC hcard",
     "Proposition 3.4, stronger bound under explicit classical labelling count"),
]


def signature(text, name):
    match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b", text)
    if not match:
        raise ValueError(f"Missing declaration {name}")
    end = text.index(" :=", match.start())
    return text[match.start():end]


def expected():
    source = "\n".join((ROOT / "HaarCorrection" / p).read_text()
                       for p in ("Extremal.lean", "Probability.lean"))
    defs = (ROOT / "HaarCorrection/Defs.lean").read_text()
    header = "\nnamespace HaarCorrectionChallenge\n\nopen HaarCorrection\n\n" \
             "variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]\n\n"
    challenge = defs + "\n-- End of verbatim independent definitions.\n" + header
    solution = "import HaarCorrection.Main\n" + header
    for name, arguments, label in TARGETS:
        sig = signature(source, name)
        challenge += f"/-- {label}. Intentional independent challenge placeholder. -/\n{sig} := by\n  sorry\n\n"
        solution += f"/-- {label}. Source-reviewed, uncompiled proof draft. -/\n{sig} := by\n  exact HaarCorrection.{name} {arguments}\n\n"
    challenge += "end HaarCorrectionChallenge\n"
    solution += "end HaarCorrectionChallenge\n"
    return challenge, solution


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    directory = ROOT / "palomar/HaarCorrection"
    for filename, content in zip(("Challenge.lean", "Solution.lean"), expected()):
        path = directory / filename
        if args.write:
            path.write_text(content)
        else:
            assert path.read_text() == content, f"Stale generated file: {path}"
    print(json.dumps({"independent_definitions": "identical", "matching_targets": len(TARGETS),
                      "mode": "write" if args.write else "check"}))


if __name__ == "__main__":
    main()
