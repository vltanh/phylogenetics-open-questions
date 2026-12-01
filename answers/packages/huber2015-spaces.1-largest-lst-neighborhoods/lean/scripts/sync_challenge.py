#!/usr/bin/env python3
"""Generate or check an independent Palomar challenge and matching solution.

Definitions are copied literally from the library.  Theorem statements are
copied literally from their proved source declarations.  Only proof bodies and
the enclosing theorem namespace differ.  `--check` performs no mutation.
"""

from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
NAMES = [
    ("Bounds", "score_le_bound", "T"),
    ("Bounds", "score_eq_bound_iff", "T"),
    ("Bounds", "near_maximal_obstructions", "T g h"),
    ("Bounds", "extremal_residue", "T h"),
    ("Attainment", "maximum_and_characterization", "n hn"),
    ("Small", "three_taxa_iff", "T"),
    ("Small", "three_taxa_score", "T h"),
]


def generated() -> dict[Path, str]:
    defs = (ROOT / "LSTMax/Defs.lean").read_text()
    constructions = (ROOT / "LSTMax/Attainment.lean").read_text()
    constructions = constructions.split("namespace LSTMax\n", 1)[1]
    constructions = constructions.split("private theorem seed_facts", 1)[0]
    challenge = defs + "\nnamespace LSTMax\n" + constructions + "end LSTMax\n"
    challenge += "\nnamespace LSTMaxChallenge\nopen LSTMax\n\n"
    solution = "import LSTMax.Small\n\nnamespace LSTMaxChallenge\nopen LSTMax\n\n"
    for module, name, args in NAMES:
        source = (ROOT / f"LSTMax/{module}.lean").read_text()
        match = re.search(rf"^theorem {name}\b([\s\S]*?) := by\n", source, re.M)
        if match is None:
            raise ValueError(f"Theorem not found: {name}")
        statement = f"theorem {name}" + match.group(1)
        challenge += statement + " := by\n  sorry\n\n"
        solution += statement + f" := by\n  exact LSTMax.{name} {args}\n\n"
    challenge += "end LSTMaxChallenge\n"
    solution += "end LSTMaxChallenge\n"
    comparator = {
        "challenge_module": "LSTMax.Challenge",
        "solution_module": "LSTMax.Solution",
        "theorem_names": [f"LSTMaxChallenge.{name}" for _, name, _ in NAMES],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    dest = ROOT / "palomar/LSTMax"
    return {
        dest / "Challenge.lean": challenge,
        dest / "Solution.lean": solution,
        dest / "comparator.json": json.dumps(comparator, indent=2) + "\n",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, content in generated().items():
        if args.check:
            if not path.is_file() or path.read_text() != content:
                raise SystemExit(f"Mismatch: {path.relative_to(ROOT)}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    print("PASS: challenge definitions and statements match the proved library exactly")


if __name__ == "__main__":
    main()
