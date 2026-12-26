#!/usr/bin/env python3
"""Generate or compare identical Challenge/Solution target signatures.

This is a source-level comparison, not elaboration or a kernel check.
"""
from pathlib import Path
import argparse
import json

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Table", "contrast_assemble", "π hπ a b hab c"),
    ("Recovery", "recover_assemble", "π hπ a b hab c"),
    ("Recovery", "columns_independent", "π hπ a b hab"),
    ("Recovery", "mixtureSpan_finrank", "π hπ a b hab"),
    ("Recovery", "affine_dimension", "π hπ a b hab"),
    ("Recovery", "residual_iff_mem", "π hπ a b hab X"),
    ("Recovery", "invariant_factorization", "π hπ a b hab L"),
]


def generated():
    common = "\nnamespace ExtraTaxonChallenge\n\nopen ExtraTaxon\nopen scoped BigOperators\n\nvariable {k : ℕ}\n\n"
    challenge = "import ExtraTaxon.Defs\n\n/-! Deliberate target placeholders only; no project proof imports. -/\n" + common
    solution = "import ExtraTaxon.Recovery\n" + common
    for module, name, args in TARGETS:
        source = (ROOT / "ExtraTaxon" / f"{module}.lean").read_text()
        header = "theorem " + name + source.split("theorem " + name, 1)[1].split(":= by", 1)[0]
        challenge += header + ":= by\n  sorry\n\n"
        solution += header + ":= by\n  exact ExtraTaxon." + name + " " + args + "\n\n"
    challenge += "end ExtraTaxonChallenge\n"
    solution += "end ExtraTaxonChallenge\n"
    config = {
        "challenge_module": "ExtraTaxon.Challenge",
        "solution_module": "ExtraTaxon.Solution",
        "theorem_names": ["ExtraTaxonChallenge." + name for _, name, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {"Challenge.lean": challenge, "Solution.lean": solution,
            "comparator.json": json.dumps(config, indent=2) + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for filename, content in generated().items():
        path = ROOT / "palomar" / "ExtraTaxon" / filename
        if args.check:
            if path.read_text() != content:
                raise SystemExit(f"source signature drift: {path}")
        else:
            path.write_text(content)
    print(f"{len(TARGETS)} source signatures {'match' if args.check else 'written'}; no Lean compilation")


if __name__ == "__main__":
    main()
