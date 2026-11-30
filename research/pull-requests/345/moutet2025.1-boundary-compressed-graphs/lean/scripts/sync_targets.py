#!/usr/bin/env python3
"""Generate/check independent definitions, identical targets, and proof wrappers.

This is a source synchronization check, not elaboration, kernel verification,
or proof that the mathematical manuscript faithfully interprets these targets.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Intervals", "span_inter_lift", "f hf s t"),
    ("Intervals", "mergeGap_lift", "f hf g h"),
    ("Intervals", "bottomUp_lift", "f hf T"),
    ("Rules", "rowRule_inflate_iff", "π σ hsec inside kind parent row"),
    ("Rules", "rowRule_fiberConstant", "π inside kind parent row hp h"),
    ("Rules", "generated_inflate_iff", "O π σ hsec inside kind H"),
    ("Rules", "generated_fiberConstant", "O π inside kind H h"),
    ("Rules", "generated_unique_quotient", "O π σ hsec inside kind H h"),
    ("Rules", "optimum_inflate_iff", "O π σ hsec inside kind rawOptimal blockOptimal rawSpec blockSpec K"),
    ("Rules", "optimum_unique_quotient", "O π σ hsec inside kind rawOptimal blockOptimal rawSpec blockSpec H hH"),
    ("Rules", "marginal_graph_transfer", "O π σ hsec inside kind rawOptimal blockOptimal rawSpec blockSpec v paths graphSpec row"),
    ("Costs", "step_idempotent", "s e"),
    ("Costs", "scan_stutter", "s xs h"),
    ("Costs", "events_stutter", "xs h"),
    ("Costs", "deletion_cost_stutter", "edges words h"),
    ("Costs", "vertex_storage_bound", "n b q hq"),
]


def render():
    definitions = (ROOT / "BoundaryCompression/Defs.lean").read_text()
    a = definitions.index("-- BEGIN SHARED DEFINITIONS")
    z = definitions.index("-- END SHARED DEFINITIONS") + len("-- END SHARED DEFINITIONS")
    shared = definitions[a:z]
    lead = "\nnamespace BoundaryCompressionChallenge\n\nopen BoundaryCompression\nopen scoped BigOperators\n\n"
    challenge = "import Mathlib\n\n" + shared + "\n" + lead
    solution = "import BoundaryCompression.Main\n" + lead
    for module, name, args in TARGETS:
        text = (ROOT / f"BoundaryCompression/{module}.lean").read_text()
        start = text.index(f"theorem {name} ")
        stop = text.index(":= by", start)
        header = text[start:stop] + ":= by\n"
        challenge += header + "  sorry\n\n"
        solution += header + f"  exact BoundaryCompression.{name} {args}\n\n"
    ending = "end BoundaryCompressionChallenge\n"
    comparator = dict(challenge_module="BoundaryCompression.Challenge",
                      solution_module="BoundaryCompression.Solution",
                      theorem_names=["BoundaryCompressionChallenge." + name for _, name, _ in TARGETS],
                      definition_names=[], permitted_axioms=["propext", "Quot.sound", "Classical.choice"],
                      enable_nanoda=True)
    audit = "import BoundaryCompression.Solution\n\n" + "\n".join(
        "#print axioms BoundaryCompressionChallenge." + name for _, name, _ in TARGETS) + "\n"
    return {"palomar/BoundaryCompression/Challenge.lean": challenge + ending,
            "palomar/BoundaryCompression/Solution.lean": solution + ending,
            "palomar/BoundaryCompression/comparator.json": json.dumps(comparator, indent=2) + "\n",
            "scripts/Audit.lean": audit}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for filename, expected in render().items():
        path = ROOT / filename
        if args.check:
            assert path.read_text() == expected, "source mismatch: " + filename
        else:
            path.write_text(expected)
    for path in ROOT.rglob("*.lean"):
        if path.name == "Challenge.lean":
            continue
        text = path.read_text()
        text = re.sub(r"/-.*?-/", "", text, flags=re.S)
        text = re.sub(r"--[^\n]*", "", text)
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text), path
    print(f"{len(TARGETS)} synchronized targets; copied definitions and admission scan passed.")
    print("Source-level checks only; Lean, Comparator, and NanoDa were not run.")


if __name__ == "__main__":
    main()
