"""Check the independent challenge against the definitions and the solution signatures."""

from argparse import ArgumentParser
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1] / "lean"
TARGET = LEAN / "palomar" / "Bicomb"
LIBRARY = LEAN / "Bicomb"


def challenge(solution):
    """Use the same constants in an environment importing only Mathlib."""
    source = (LIBRARY / "Model.lean").read_text()
    body = solution[solution.index("namespace BicombChallenge"):]
    stubs, count = re.subn(r":=\n  Bicomb\.[^\n]*", ":= by\n  sorry", body)
    if count != len(re.findall("^theorem ", body, re.M)):
        raise ValueError("each Solution theorem should apply a library theorem")
    return source + "\n" + stubs


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    solution = (TARGET / "Solution.lean").read_text()
    names = re.findall(r"^theorem (\w+)", solution, re.M)
    if not names or len(set(names)) != len(names):
        raise ValueError("missing or duplicate theorem")
    config = {
        "challenge_module": "Bicomb.Challenge",
        "solution_module": "Bicomb.Solution",
        "theorem_names": ["BicombChallenge." + name for name in names],
        "definition_names": [],
        "enable_nanoda": True,
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }
    for path, contents in {
        TARGET / "Challenge.lean": challenge(solution),
        TARGET / "comparator.json": json.dumps(config, indent=2) + "\n",
    }.items():
        if args.write:
            path.write_text(contents)
        elif path.read_text() != contents:
            raise SystemExit(f"stale generated file: {path.relative_to(LEAN)}")
    print("Challenge definitions and signatures match the library and solution")


if __name__ == "__main__":
    main()
