#!/usr/bin/env python3
"""Generate or check independent Palomar statements from the reviewed source.

Run with --write after an intentional source change, or with --check for review.
This checks source text, not Lean elaboration or Comparator equivalence.
"""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BEGIN = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"
# (module, source declaration, exported name, paper location)
TARGETS = [
    ("Main", "cherry_model", "cherry_model", "Proposition 1"),
    ("Main", "profile_eval", "profile_eval", "Proposition 1"),
    ("Main", "profile_degree", "profile_degree", "Proposition 1"),
    ("Main", "profile_coefficient", "profile_coefficient", "Proposition 1"),
    ("Main", "response_pos", "response_pos", "Proposition 1"),
    ("Main", "observation_eq_iff", "observation_eq_iff", "Proposition 1"),
    ("Main", "moment_identity", "moment_identity", "Theorem 2"),
    ("Main", "moments_identify", "moments_identify", "Theorem 2"),
    ("Main", "profile_identifies", "profile_identifies", "Theorem 2"),
    ("Main", "product_inverse", "product_inverse", "Theorem 2"),
    ("Main", "stem_inverse", "stem_inverse", "Theorem 2"),
    ("Main", "pendant_inverse", "pendant_inverse", "Theorem 2"),
    ("Chebyshev", "sampled_zero", "translated_power_sampling", "Lemma 3"),
    ("Main", "finite_reference_identifies", "finite_reference_identifies", "Theorem 4"),
    ("Main", "observed_reference_identifies", "observed_reference_identifies", "Theorem 4"),
    ("Sampling", "six_reference_identifies", "six_reference_identifies", "Theorem 4"),
    ("Sampling", "sampling_identifies", "sampling_identifies", "Theorem 4"),
    ("Main", "response_one", "response_one", "Proposition 5"),
    ("Main", "positive_one_collision", "positive_one_collision", "Proposition 5"),
    ("Collisions", "equal_radius_collision", "equal_radius_collision", "Theorem 6"),
    ("Collisions", "arbitrarily_many_references", "arbitrarily_many_references", "Theorem 6"),
    ("Collisions", "source_region", "source_region", "Theorem 6"),
    ("Collisions", "baseline_source_region", "baseline_source_region", "Theorem 6"),
    ("Collisions", "unequal_constituent_distances", "unequal_constituent_distances", "Theorem 6"),
]


def shared_definitions() -> str:
    text = (ROOT / "MisaCherry/Defs.lean").read_text()
    assert text.count(BEGIN) == text.count(END) == 1
    return text[text.index(BEGIN):text.index(END) + len(END)]


def statement(module: str, name: str) -> str:
    text = (ROOT / f"MisaCherry/{module}.lean").read_text()
    match = re.search(r"^theorem " + re.escape(name) + r"\b([\s\S]*?) := by", text, re.M)
    assert match, (module, name)
    header = match.group(1).strip()
    depth = 0
    split = None
    for i, ch in enumerate(header):
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth -= 1
        elif ch == ":" and depth == 0:
            split = i
            break
    assert split is not None, (module, name)
    binders, result = header[:split].strip(), header[split + 1:].strip()
    if module == "Chebyshev":
        result = re.sub(r"\bprofile\b", "Chebyshev.profile", result)
    return (f"∀ {binders},\n    " if binders else "") + result


def outputs() -> dict[Path, str]:
    shared = shared_definitions()
    challenge = "import Mathlib\n\n" + shared + "\n"
    challenge += "open MisaCherry\n\nnamespace MisaCherryChallenge\n\n"
    solution = "import MisaCherry.Sampling\nimport MisaCherry.Collisions\n\n"
    solution += "open MisaCherry\n\nnamespace MisaCherryChallenge\n\n"
    for module, original, exported, section in TARGETS:
        declaration = f"/-- Paper {section}. -/\ntheorem {exported} :\n    {statement(module, original)} := by\n"
        qualified = "MisaCherry." + ("Chebyshev." if module == "Chebyshev" else "") + original
        challenge += declaration + "  sorry\n\n"
        solution += declaration + f"  exact {qualified}\n\n"
    challenge += "end MisaCherryChallenge\n"
    solution += "end MisaCherryChallenge\n"
    comparator = {
        "challenge_module": "MisaCherry.Challenge",
        "solution_module": "MisaCherry.Solution",
        "theorem_names": [f"MisaCherryChallenge.{t[2]}" for t in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    directory = ROOT / "palomar/MisaCherry"
    return {
        directory / "Challenge.lean": challenge,
        directory / "Solution.lean": solution,
        directory / "comparator.json": json.dumps(comparator, indent=2) + "\n",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, expected in outputs().items():
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
        else:
            assert path.read_text() == expected, f"stale generated file: {path}"
    print(f"{len(TARGETS)} target signatures and the complete independent definition block match.")


if __name__ == "__main__":
    main()
