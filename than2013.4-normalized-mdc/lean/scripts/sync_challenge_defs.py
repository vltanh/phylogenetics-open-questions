#!/usr/bin/env python3
"""Generate/check the independent Palomar challenge and exact-statement solution."""
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    "Main": ["universal_witness", "true_minimizer_iff", "rival_minimizer_iff",
             "normalization_expands", "normalization_strictly_expands"],
    "Correction": ["corrected_cat_minimizer_iff", "corrected_bal_minimizer_iff"],
    "Uniqueness": ["shape_weight_classification"],
}


def render():
    definitions = (ROOT / "NormalizedMDC/Defs.lean").read_text()
    correction = (ROOT / "NormalizedMDC/Correction.lean").read_text()
    extra = correction[correction.index("/-- The correction"):correction.index("/-- A strictly positive witness")]
    definitions += "\nnamespace NormalizedMDC\nopen Tree\n\n" + extra + "\nend NormalizedMDC\n"
    uniqueness = (ROOT / "NormalizedMDC/Uniqueness.lean").read_text()
    unique_defs = uniqueness[uniqueness.index("def twoSidedCatScore"):uniqueness.index("theorem collapsed_kernel")]
    definitions += "\nnamespace NormalizedMDC\n\n" + unique_defs + "\nend NormalizedMDC\n"
    challenge = definitions + "\nnamespace NormalizedMDCChallenge\nopen NormalizedMDC\n\n"
    solution = ("module\n\npublic import NormalizedMDC.Main\npublic import NormalizedMDC.Correction\npublic import NormalizedMDC.Uniqueness\n\n@[expose] public section\n\n"
                "namespace NormalizedMDCChallenge\nopen NormalizedMDC\n\n")
    for module, names in TARGETS.items():
        source = (ROOT / f"NormalizedMDC/{module}.lean").read_text()
        for name in names:
            match = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? := by", source, re.M)
            if not match:
                raise ValueError(f"Cannot find theorem {name}")
            signature = match.group()
            challenge += signature + "\n  sorry\n\n"
            solution += signature + f"\n  apply NormalizedMDC.{name} <;> assumption\n\n"
    challenge += "end NormalizedMDCChallenge\n"
    solution += "end NormalizedMDCChallenge\n"
    return {"Challenge.lean": challenge, "Solution.lean": solution}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    dest = ROOT / "palomar/NormalizedMDC"
    for name, text in render().items():
        path = dest / name
        if args.check:
            if not path.exists() or path.read_text() != text:
                raise SystemExit(f"Out of sync: {path}")
        else:
            path.write_text(text)
    print("Palomar definitions and theorem statements match the source modules.")


if __name__ == "__main__":
    main()
