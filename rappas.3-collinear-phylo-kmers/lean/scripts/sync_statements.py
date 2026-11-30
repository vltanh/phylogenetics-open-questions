#!/usr/bin/env python3
"""Synchronize independent Comparator interfaces; --check performs a static audit.

This is source correspondence, not Lean elaboration or kernel verification.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Main", "fresh_after", "h hab"),
    ("Main", "fresh_union", "h hab"),
    ("Main", "chain_ordered", "h"),
    ("Main", "chain_score_is_union", "h"),
    ("Main", "chain_le_dp", "h"),
    ("Main", "dp_attained", "k w anchors n a ha"),
    ("Main", "optimum_exact", "k w anchors n hn"),
    ("Main", "certified_table_exact", "k w anchors d hu ha"),
    ("Counterexample", "emit_pos", "c a"),
    ("Counterexample", "emit_sum", "c"),
    ("Counterexample", "window_in_bounds", "k j hj t"),
    ("Counterexample", "shifted_window", "k j word"),
    ("Counterexample", "boundary_window", "k word"),
    ("Counterexample", "same_database", "k word"),
    ("Counterexample", "same_database_vector", "k"),
    ("Counterexample", "full_collinear_self", "center n"),
    ("Counterexample", "no_full_collinear_shift", "k hk"),
    ("Counterexample", "no_database_decoder", "k hk"),
]
# Correct the first target's explicit proof arguments (the site is implicit).
TARGETS[0] = ("Main", "fresh_after", "hab hp")


def definitions():
    blocks = []
    for file, marker in [("Defs", "SHARED"), ("Counterexample", "COUNTEREXAMPLE")]:
        text = (ROOT / "Collinear" / f"{file}.lean").read_text()
        start, end = f"-- BEGIN {marker} DEFINITIONS", f"-- END {marker} DEFINITIONS"
        assert text.count(start) == text.count(end) == 1
        blocks.append(text[text.index(start):text.index(end) + len(end)])
    return "\n\n".join(blocks) + "\n\n"


def header(module, name):
    text = (ROOT / "Collinear" / f"{module}.lean").read_text()
    match = re.search(r"\btheorem " + re.escape(name) + r"\b", text)
    assert match, name
    stop = text.index(" := by", match.start())
    return text[match.start():stop]


def render():
    common = "\nnoncomputable section\nnamespace CollinearChallenge\nopen Collinear\n\n"
    challenge = "import Mathlib\n\n" + definitions() + common
    solution = "import Collinear.Main\nimport Collinear.Counterexample\n" + common
    for module, name, args in TARGETS:
        declaration = header(module, name)
        challenge += declaration + " := by\n  sorry\n\n"
        solution += declaration + f" := by\n  exact Collinear.{name} {args}\n\n"
    challenge += "end CollinearChallenge\n"
    solution += "end CollinearChallenge\n"
    comparator = {
        "challenge_module": "Collinear.Challenge", "solution_module": "Collinear.Solution",
        "theorem_names": [f"CollinearChallenge.{name}" for _, name, _ in TARGETS],
        "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {"Challenge.lean": challenge, "Solution.lean": solution,
            "comparator.json": json.dumps(comparator, indent=2) + "\n"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for file, content in render().items():
        path = ROOT / "palomar" / "Collinear" / file
        if args.check:
            assert path.read_text() == content, f"stale interface: {path}"
        else:
            path.write_text(content)
    proof_files = list((ROOT / "Collinear").glob("*.lean")) + [ROOT / "palomar/Collinear/Solution.lean"]
    for file in proof_files:
        code = re.sub(r"/\-.*?\-/", "", file.read_text(), flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", code), str(file)
    print(f"{len(TARGETS)} target signatures and two definition blocks synchronized; proof sources have no admissions.")
    print("Static source audit only: Lean, Comparator, NanoDa and axiom dependencies not run.")


if __name__ == "__main__":
    main()
