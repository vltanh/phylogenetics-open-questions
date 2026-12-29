#!/usr/bin/env python3
"""Generate/check independent Challenge, Solution and Comparator declarations.

The Challenge imports only Mathlib. Its definitions are copied literally from
Defs.lean, under exactly the same names. Solution imports the proof library and
restates each Challenge signature literally. This is a source-level consistency
check, not a Lean build or a successful Comparator run.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = json.loads((ROOT / "scripts/targets.json").read_text())


def render():
    definitions = (ROOT / "SandwichUniqueness/Defs.lean").read_text()
    start = definitions.index("-- BEGIN SHARED DEFINITIONS")
    finish = definitions.index("-- END SHARED DEFINITIONS") + len("-- END SHARED DEFINITIONS")
    shared = definitions[start:finish]
    heading = "namespace SandwichUniquenessChallenge\n\nopen SandwichUniqueness\n\nvariable {α : Type*} [DecidableEq α]\n\n"
    challenge = "module\n\npublic import Mathlib\n\n@[expose] public section\n\n" + shared + "\n\n" + heading
    solution = "module\n\npublic import SandwichUniqueness.Main\n\n@[expose] public section\n\n" + heading
    for target in TARGETS:
        source = (ROOT / f"SandwichUniqueness/{target['module']}.lean").read_text()
        match = re.search(r"^theorem " + re.escape(target["name"]) + r"\b", source, re.M)
        if match is None:
            raise ValueError(target["name"])
        signature = source[match.start():source.index(":=", match.end())].rstrip()
        note = f"/-- {target['paper']}; source-reviewed, uncompiled draft. -/\n"
        challenge += note + signature + " := by\n  sorry\n\n"
        solution += note + signature + f" := by\n  exact SandwichUniqueness.{target['name']} {target['args']}\n\n"
    challenge += "end SandwichUniquenessChallenge\n"
    solution += "end SandwichUniquenessChallenge\n"
    config = {"challenge_module": "SandwichUniqueness.Challenge",
              "solution_module": "SandwichUniqueness.Solution",
              "theorem_names": ["SandwichUniquenessChallenge." + t["name"] for t in TARGETS],
              "definition_names": [],
              "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
              "enable_nanoda": True}
    return {"Challenge.lean": challenge, "Solution.lean": solution,
            "comparator.json": json.dumps(config, indent=2) + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    destination = ROOT / "palomar/SandwichUniqueness"
    for name, content in render().items():
        path = destination / name
        if args.check:
            assert path.read_text() == content, f"Out of sync: {path}"
        else:
            path.write_text(content)
    print(f"{'Checked' if args.check else 'Generated'} {len(TARGETS)} exact signatures and shared definitions.")


if __name__ == "__main__":
    main()
