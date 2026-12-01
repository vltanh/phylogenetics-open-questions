#!/usr/bin/env python3
"""Generate matching submission statements from canonical proof-source headers.

This script does not invoke Lean. The Challenge's imports are definition-only.
Use --check to compare without modifying any submission file.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "palomar/JCFibres"
TARGETS = [
    ("Fourier", "fourier_table", "v g1 g2 g3 g4"),
    ("Fourier", "observable_complete", "v w"),
    ("Algebra", "delta_factor", "v"),
    ("Algebra", "covariance_factor", "v"),
    ("Algebra", "nonzero_delta_excludes_zero_weight", "v hd"),
    ("Algebra", "decode_inverse", "v hn hd hc"),
    ("Reconstruction", "nonzero_candidate", "v hn hd hc"),
    ("Reconstruction", "decode_forward", "d hplane t u hc"),
    ("Reconstruction", "decode_encode", "d t u hc"),
    ("Reconstruction", "decode_nonzero", "d t u hc"),
    ("Reconstruction", "regular_fibre_enumeration", "d hr hp v"),
    ("Bounds", "quartic_degree", "d"),
    ("Bounds", "regular_finite_fibre_bound", "d hr s hs"),
    ("Bounds", "regular_fibre_list_bound", "d hr hp"),
    ("Witness", "sample_regular", ""),
    ("Witness", "sample_quartic", "t"),
    ("Witness", "sample_roots", "s t hs"),
    ("Witness", "candidate_observations", "s hs k"),
    ("Witness", "candidate_biological_iff", "s hl hu k"),
    ("Witness", "six_distinct", ""),
    ("Witness", "six_preimages_exact", "v"),
    ("Witness", "witness_interior", "v hv"),
    ("Witness", "six_full_fourier_preimages", "v"),
]


def header(module, name):
    source = (ROOT / "JCFibres" / f"{module}.lean").read_text()
    matches = re.findall(r"(?ms)^theorem " + re.escape(name) + r"\b(.*?) := by", source)
    assert len(matches) == 1, (module, name)
    return "theorem " + name + matches[0] + " := by\n"


def outputs():
    common = "\nnamespace JCFibresChallenge\n\nopen JCFibres\n\n"
    challenge = (
        "import JCFibres.Defs\nimport JCFibres.WitnessDefs\n\n"
        "/-! Independent target statements. Intentional holes occur only here.\n"
        "The canonical imported modules contain definitions, not result proofs. -/\n"
        + common
    )
    solution = (
        "import JCFibres.Main\n\n"
        "/-! Matching solutions. This module does not import the Challenge. -/\n" + common
    )
    for module, name, arguments in TARGETS:
        h = header(module, name)
        challenge += h + "  sorry\n\n"
        solution += h + f"  exact JCFibres.{name} {arguments}".rstrip() + "\n\n"
    challenge += "end JCFibresChallenge\n"
    solution += "end JCFibresChallenge\n"
    comparator = {
        "challenge_module": "JCFibres.Challenge",
        "solution_module": "JCFibres.Solution",
        "theorem_names": ["JCFibresChallenge." + name for _, name, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = (
        "import JCFibres.Main\n\n"
        "/-! Run later with `lake env lean scripts/Audit.lean`.\n"
        "These commands have not been executed for this uncompiled draft. -/\n\n"
        + "".join(f"#print axioms JCFibres.{name}\n" for _, name, _ in TARGETS)
    )
    return {
        DEST / "Challenge.lean": challenge,
        DEST / "Solution.lean": solution,
        DEST / "comparator.json": json.dumps(comparator, indent=2) + "\n",
        ROOT / "scripts/Audit.lean": audit,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, content in outputs().items():
        if args.check:
            assert path.read_text() == content, f"Stale submission file: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    print(f"{len(TARGETS)} canonical theorem headers and submission files match")


if __name__ == "__main__":
    main()
