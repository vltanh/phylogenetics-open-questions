#!/usr/bin/env python3
"""Generate, or check, independent Palomar definitions and exact signatures."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Algebra", "factors_positive", "factors_positive hq hp"),
    ("Algebra", "resolved_wrong_loses", "resolved_wrong_loses hq hp hba hac hbc"),
    ("Boundary", "balanced_score_derivative", "balanced_score_derivative w hq hs hs1"),
    ("Boundary", "interior_star_improves", "interior_star_improves hq hs hs1 hw"),
    ("Boundary", "saturated_improves", "saturated_improves hq hw"),
    ("Main", "log_maximum_topology", "log_maximum_topology hq hw hmax"),
    ("Main", "maximum_topology", "maximum_topology hq hw hmax"),
    ("Main", "exists_maximum", "exists_maximum q n"),
    ("Robustness", "pairwise_perturbation", "pairwise_perturbation hq hw hac hbc hsignal herror"),
    ("Robustness", "mixture_favours", "mixture_favours weight data hweight hnonzero hdata"),
    ("Robustness", "pair_kernel_decreases", "pair_kernel_decreases hc hr hst"),
    ("Robustness", "stationary_baseline", "stationary_baseline hq π hπ"),
    ("Robustness", "spectral_agreement_order", "spectral_agreement_order weight rate hc hst hw hr hne"),
    ("Robustness", "spectral_certificate_favours", "spectral_certificate_favours weight rate w hq hbase hc hst hweight hrate hne hmass hab hac hbc"),
    ("Robustness", "early_component_favours", "early_component_favours w hq hbase hbt het hα hα1 hmass hab hac hbc"),
]


def generated():
    definitions = (ROOT / "SymmetricTriples/Defs.lean").read_text()
    challenge = definitions + "\nopen scoped BigOperators\n\nnamespace SymmetricTriplesChallenge\n\nopen SymmetricTriples\n\n"
    solution = "import SymmetricTriples.Robustness\n\nopen scoped BigOperators\n\nnamespace SymmetricTriplesChallenge\n\nopen SymmetricTriples\n\n"
    for module, name, proof in TARGETS:
        text = (ROOT / f"SymmetricTriples/{module}.lean").read_text()
        match = re.search(r"\btheorem " + re.escape(name) + r"\b[\s\S]*? := by", text)
        assert match, name
        header = match.group(0)[:-len(" := by")]
        challenge += header + " := by\n  sorry\n\n"
        solution += header + " := by\n  exact SymmetricTriples." + proof + "\n\n"
    challenge += "end SymmetricTriplesChallenge\n"
    solution += "end SymmetricTriplesChallenge\n"
    config = {
        "challenge_module": "SymmetricTriples.Challenge",
        "solution_module": "SymmetricTriples.Solution",
        "theorem_names": ["SymmetricTriplesChallenge." + name for _, name, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import SymmetricTriples.Robustness\n\n"
    audit += "\n".join("#print axioms SymmetricTriples." + name for _, name, _ in TARGETS) + "\n"
    return {"palomar/SymmetricTriples/Challenge.lean": challenge,
            "palomar/SymmetricTriples/Solution.lean": solution,
            "palomar/SymmetricTriples/comparator.json": json.dumps(config, indent=2) + "\n",
            "scripts/Audit.lean": audit}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, expected in generated().items():
        target = ROOT / path
        if args.check:
            assert target.read_text() == expected, f"stale generated file: {path}"
        else:
            target.write_text(expected)
    for path in list((ROOT / "SymmetricTriples").glob("*.lean")) + [ROOT / "palomar/SymmetricTriples/Solution.lean"]:
        text = re.sub(r"/\-[\s\S]*?\-/|--[^\n]*", "", path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", text), path
        if "∑" in text:
            assert re.search(r"open scoped[^\n]*\bBigOperators\b", text), path
    definitions = (ROOT / "SymmetricTriples/Defs.lean").read_text()
    assert "\nnoncomputable section\n" in definitions
    assert definitions.rstrip().endswith("end SymmetricTriples\n\nend")
    print(f"{len(TARGETS)} exact Challenge/Solution signatures; copied definitions match; no proof admissions")
    print("Source check only: Lean, Comparator and NanoDa were not executed.")


if __name__ == "__main__":
    main()
