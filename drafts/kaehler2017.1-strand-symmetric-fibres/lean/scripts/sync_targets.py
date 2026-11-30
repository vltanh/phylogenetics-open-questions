#!/usr/bin/env python3
"""Generate or compare identical Challenge/Solution target signatures.

This is a source-level comparison, not elaboration or a kernel check.
"""
from pathlib import Path
import argparse
import json

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Algebra", "observation_invariant", "σ hσ t M hd hn"),
    ("Interior", "perturb_interior", "c σ hσ hcomm M hM hcompat m t hb ht"),
    ("Algebra", "perturb_not_relabelled", "σ hσ hmoved M hA s t hs ht hne"),
    ("FourState", "exceptional_family", "M hM hc"),
    ("Interior", "perturb_tendsto", "σ M hp"),
    ("Algebra", "extended_observation_invariant", "σ hσ t M hd hn K L"),
    ("FourState", "collision_iff_not_asymmetric", "p hp"),
]


def generated():
    common = "\nnamespace StrandFibresChallenge\n\nopen StrandFibres\nopen scoped Topology\n\nvariable {ι : Type*} [Fintype ι]\n\n"
    challenge = "import StrandFibres.Defs\n\n/-! Deliberate target placeholders only; no project proof imports. -/\n" + common
    solution = "import StrandFibres.FourState\n" + common
    for module, name, args in TARGETS:
        source = (ROOT / "StrandFibres" / f"{module}.lean").read_text()
        header = "theorem " + name + source.split("theorem " + name, 1)[1].split(":= by", 1)[0]
        challenge += header + ":= by\n  sorry\n\n"
        solution += header + ":= by\n  exact StrandFibres." + name + " " + args + "\n\n"
    challenge += "end StrandFibresChallenge\n"
    solution += "end StrandFibresChallenge\n"
    config = {
        "challenge_module": "StrandFibres.Challenge",
        "solution_module": "StrandFibres.Solution",
        "theorem_names": ["StrandFibresChallenge." + name for _, name, _ in TARGETS],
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
        path = ROOT / "palomar" / "StrandFibres" / filename
        if args.check:
            if path.read_text() != content:
                raise SystemExit(f"source signature drift: {path}")
        else:
            path.write_text(content)
    print(f"{len(TARGETS)} source signatures {'match' if args.check else 'written'}; no Lean compilation")


if __name__ == "__main__":
    main()
