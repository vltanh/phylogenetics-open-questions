#!/usr/bin/env python3
"""Generate or check the independent Palomar Challenge and Solution.

The Challenge imports only Mathlib. It receives verbatim copies of the three
definition modules, with their imports removed, and the library's exact theorem
signatures. Its intentional holes belong only to the challenge environment.
The Solution imports the proved library and gives the identical signatures.
Run with --check for a read-only byte-for-byte packaging check; no Lean is run.
"""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / "GaussianSupport"
DEST = ROOT / "palomar" / "GaussianSupport"
DEFINITIONS = ["Defs", "RobustDefs", "FamilyDefs"]
# Module, declaration, explicit arguments used by the solution forwarding proof.
THEOREMS = [
    ("Model", "pendant_exists", ""),
    ("Model", "cfn_bridge", "a x ha t p"),
    ("Model", "probability_sum", "t x"),
    ("Model", "probability_positive", "t x hx p"),
    ("Model", "counts_positive", "p"),
    ("Model", "counts_sum", ""),
    ("Model", "exact_expected_counts", "p"),
    ("Model", "positive_common_scale", ""),
    ("Model", "likelihood_factor", "t x"),
    ("Peaks", "weighted_peak_le", "r s u v p q hu hv hp hq hbalance"),
    ("Peaks", "weighted_peak_lt", "r s u v p q hrpos hu hv hp hq hbalance hne"),
    ("Peaks", "profile_maxima", "t"),
    ("Integrals", "evidence_exact", "t"),
    ("Main", "same_unique_best", "t ht"),
    ("Main", "profile_support_exact", ""),
    ("Main", "posterior_support_exact", ""),
    ("Main", "support_reversal", ""),
    ("Main", "gap_lower_bound", ""),
    ("Main", "normalized_mass_reversal", ""),
    ("Family", "family_cfn_bridge", "a q x ha t p"),
    ("Family", "family_pendant_exists", "q hq₀ hq₁"),
    ("Family", "family_probability_sum", "t q x"),
    ("Family", "family_probability_positive", "t q x hq₀ hq₁ hx p"),
    ("Family", "family_normalization", "t q x hA"),
    ("Family", "family_scale_positive", "q hq₀ hq₁"),
    ("Family", "family_parameter_range", "q hq₀ hq₁"),
    ("Robust", "gMass8_integral", "v"),
    ("Robust", "gMass4_integral", "v"),
    ("Robust", "robust_bernstein_identity", "v"),
    ("Robust", "robust_coefficient_positive", "i"),
    ("Robust", "kernel_mass_reversal", "hv0 hv1"),
    ("Robust", "kernel8_peak", "hv0 hv1"),
    ("Robust", "kernel4_peak", "hv0 hv1"),
    ("Family", "continuum_same_unique_best", "q hq₀ hq₁"),
    ("Family", "continuum_support_reversal", "q hq₀ hq₁"),
    ("Obstruction", "no_close_B_surrogate", "p₀ p₁ m₀ m₁ hp₀ hp₁ hm₀ hm₁"),
]


def signature(module, name):
    source = (LIB / (module + ".lean")).read_text()
    match = re.search(r"^theorem " + re.escape(name) + r"(?=\s).*? := by", source, re.M | re.S)
    if not match:
        raise ValueError(f"Missing declaration: {module}.{name}")
    return match.group(0)[:-len(" := by")]


def artifacts():
    common = "noncomputable section\nopen scoped BigOperators\nopen GaussianSupport\n\nnamespace GaussianSupportChallenge\n\n"
    challenge = "import Mathlib\n\n/- Independent statement environment; deliberate challenge holes only. -/\n\n"
    for module in DEFINITIONS:
        source = (LIB / (module + ".lean")).read_text()
        body = "\n".join(line for line in source.splitlines() if not line.startswith("import ")).lstrip("\n")
        challenge += f"-- BEGIN COPY {module}.lean\n{body}\n-- END COPY {module}.lean\n\n"
    challenge += common
    solution = "import GaussianSupport.Main\n\n" + common
    for module, name, args in THEOREMS:
        statement = signature(module, name)
        challenge += statement + " := by\n  sorry\n\n"
        solution += statement + " := by\n  exact GaussianSupport." + name + (" " + args if args else "") + "\n\n"
    challenge += "end GaussianSupportChallenge\n"
    solution += "end GaussianSupportChallenge\n"
    comparator = {
        "challenge_module": "GaussianSupport.Challenge",
        "solution_module": "GaussianSupport.Solution",
        "theorem_names": ["GaussianSupportChallenge." + name for _, name, _ in THEOREMS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import GaussianSupport.Main\n\n-- Run after compilation to inspect actual kernel axiom dependencies.\n"
    audit += "\n".join("#print axioms GaussianSupport." + name for _, name, _ in THEOREMS) + "\n"
    return {
        DEST / "Challenge.lean": challenge,
        DEST / "Solution.lean": solution,
        DEST / "comparator.json": json.dumps(comparator, indent=2) + "\n",
        ROOT / "scripts" / "Audit.lean": audit,
    }


def main():
    if sys.argv[1:] not in ([], ["--check"]):
        raise SystemExit("Usage: sync_challenge_defs.py [--check]")
    check = sys.argv[1:] == ["--check"]
    generated = artifacts()
    for path, expected in generated.items():
        if check:
            if not path.exists() or path.read_text() != expected:
                raise SystemExit(f"Stale generated file: {path.relative_to(ROOT)}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    # Source scan is deliberately distinguished from kernel axiom checking.
    scan = list(LIB.glob("*.lean")) + [DEST / "Solution.lean"]
    for path in scan:
        if re.search(r"\b(?:sorry|admit|axiom|unsafe)\b", path.read_text()):
            raise SystemExit(f"Unreviewed proof token in {path.relative_to(ROOT)}")
    print(f"{'Checked' if check else 'Generated'} three shared definition copies, {len(THEOREMS)} identical theorem signatures, comparator and axiom-audit driver.")
    print("Library and Solution source scan: no sorry, admit, custom axiom or unsafe declaration. Lean and comparator not run.")


if __name__ == "__main__":
    main()
