#!/usr/bin/env python3
"""Generate/check independent Palomar definitions and exact theorem signatures."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Main", "cover_family", "hp hq"),
    ("Main", "recognition_family", "p q"),
    ("Queries", "transcript_stability", "D f g"),
    ("Queries", "deterministic_query_bound", "D base changed cell hinj hchange hdiff"),
    ("Queries", "randomized_query_bound", "weight hw hsum algorithm base changed cell hinj hchange answer₀ answer hdiff ε h₀ h₁"),
    ("Main", "cover_deterministic_bound", "D h₀ h₁"),
    ("Main", "recognition_deterministic_bound", "D h₀ h₁"),
    ("Main", "cover_randomized_bound", "weight hw hsum algorithm ε h₀ h₁"),
    ("Main", "recognition_randomized_bound", "weight hw hsum algorithm ε h₀ h₁"),
    ("Graphs", "approximation_gap", "hp hq a b ρ hρ A₀ A₁ B₀ B₁ h₀ h₁"),
]


def signature(module, name):
    text = (ROOT / "BiconvexInput" / f"{module}.lean").read_text()
    match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b", text)
    if match is None:
        raise AssertionError(f"Missing theorem {name}")
    end = text.index(" := by", match.start())
    return text[match.start():end]


def expected():
    definitions = (ROOT / "BiconvexInput" / "Defs.lean").read_text()
    shared = definitions.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split(
        "-- END SHARED DEFINITIONS", 1)[0]
    challenge = """module

public import Mathlib

/-! Independent Palomar targets. Only the intentional theorem bodies below
are admissions. Definitions are copied literally from the source library. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
""" + shared + """-- END SHARED DEFINITIONS

namespace BiconvexInputChallenge
open BiconvexInput
open scoped BigOperators

"""
    solution = """module

public import BiconvexInput.Main

/-! Exact Challenge signatures, proved from the source-reviewed library. -/

@[expose] public section

namespace BiconvexInputChallenge
open BiconvexInput
open scoped BigOperators

"""
    for module, name, args in TARGETS:
        sig = signature(module, name)
        challenge += sig + " := by\n  sorry\n\n"
        solution += sig + f" := by\n  exact BiconvexInput.{name} {args}\n\n"
    challenge += "end BiconvexInputChallenge\n"
    solution += "end BiconvexInputChallenge\n"
    comparator = {
        "challenge_module": "BiconvexInput.Challenge",
        "solution_module": "BiconvexInput.Solution",
        "theorem_names": [f"BiconvexInputChallenge.{n}" for _, n, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        "Challenge.lean": challenge,
        "Solution.lean": solution,
        "comparator.json": json.dumps(comparator, indent=2) + "\n",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    destination = ROOT / "palomar" / "BiconvexInput"
    for name, content in expected().items():
        target = destination / name
        if args.check:
            assert target.read_text() == content, f"Interface drift: {name}"
        else:
            target.write_text(content)
    print(f"{'Checked' if args.check else 'Generated'} shared definitions and {len(TARGETS)} exact interfaces.")


if __name__ == "__main__":
    main()
