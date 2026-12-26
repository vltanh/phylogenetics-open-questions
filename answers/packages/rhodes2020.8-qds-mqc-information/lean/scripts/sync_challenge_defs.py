#!/usr/bin/env python3
"""Keep copied definitions and exact public theorem statements synchronized.

The Challenge is independent (Mathlib only). Solution proofs import Main and
apply its results. This text check is not Lean elaboration or kernel checking.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def outputs():
    definitions = (ROOT / "QDSInformation/Defs.lean").read_text()
    main = (ROOT / "QDSInformation/Main.lean").read_text()
    headers = re.findall(r"(?m)^theorem (\w+)([\s\S]*?) := by", main)
    challenge = definitions + "\nnamespace QDSInformationChallenge\nopen QDSInformation\nopen scoped BigOperators\n\n"
    solution = "import QDSInformation.Main\n\nnamespace QDSInformationChallenge\nopen QDSInformation\nopen scoped BigOperators\n\n"
    for name, statement in headers:
        heading = "theorem " + name + statement + " := by\n"
        challenge += heading + "  sorry\n\n"
        solution += heading + "  apply QDSInformation." + name + " <;> assumption\n\n"
    challenge += "end QDSInformationChallenge\n"
    solution += "end QDSInformationChallenge\n"
    config = {
        "challenge_module": "QDSInformation.Challenge",
        "solution_module": "QDSInformation.Solution",
        "theorem_names": ["QDSInformationChallenge." + n for n, _ in headers],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import QDSInformation.Main\n\n" + "".join(
        "#print axioms QDSInformation." + n + "\n" for n, _ in headers)
    return {
        ROOT / "palomar/QDSInformation/Challenge.lean": challenge,
        ROOT / "palomar/QDSInformation/Solution.lean": solution,
        ROOT / "palomar/QDSInformation/comparator.json": json.dumps(config, indent=2) + "\n",
        ROOT / "scripts/Audit.lean": audit,
    }, len(headers)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files, count = outputs()
    for path, wanted in files.items():
        if args.check:
            assert path.read_text() == wanted, f"Not synchronized: {path}"
        else:
            path.write_text(wanted)
    print(f"PASS: independent definitions and {count} exact theorem statements synchronized")


if __name__ == "__main__":
    main()
