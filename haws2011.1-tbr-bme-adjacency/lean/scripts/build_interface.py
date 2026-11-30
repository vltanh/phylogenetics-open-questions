#!/usr/bin/env python3
"""Maintain the independent Palomar interface and check literal source alignment.

Run with --check for a read-only check. The Challenge imports Mathlib only and
repeats the library definitions literally. Its theorem holes are intentional.
The Solution repeats each statement and applies the corresponding proved draft.
This checks text, not elaboration, type correctness, or kernel validity.
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "palomar" / "TBRAdjacency"
GROUPS = [
    ("FiniteExposure", "", [
        ("finite_strict_bound", "Lemma 2.1"),
        ("refine_exposure", "Lemma 2.2"),
    ]),
    ("Gluing", "variable {A B : Type*} [Fintype A] [Fintype B]\n", [
        ("leftProj_glue", "Lemma 3.1 (left)"),
        ("rightProj_glue", "Lemma 3.1 (right)"),
        ("crossSum_glue", "Lemma 3.1 (cut)"),
        ("four_in_split", "Lemma 3.3 (split membership)"),
        ("four_iff_marginals", "Lemma 3.2"),
        ("four_exposure", "Lemma 3.3"),
    ]),
    ("Diagonal", "variable {A B : Type*} [Fintype A] [Fintype B]\n", [
        ("scalar_diagonal", "Lemma 4.1 (diagonal tie)"),
        ("scalar_gaps", "Lemma 4.1 (exact gaps)"),
        ("scalar_off_strict", "Lemma 4.1 (strictness)"),
        ("diagonal_exposure", "Theorem 4.2"),
        ("four_moment_independence", "Lemma 4.3"),
        ("flat_parallelogram", "Lemma 4.4"),
        ("parallelogram_tie", "Lemma 4.5"),
    ]),
    ("Rooting", "variable {A : Type*} [DecidableEq A]\n", [
        ("rootProfile_nonneg", "Lemma 5.1 (nonnegativity)"),
        ("rootProfile_pos_iff", "Lemma 5.1 (support)"),
        ("rootProfile_sum", "Lemma 5.1 (normalization)"),
        ("exists_positive_profile", "Lemma 5.1 (positive coordinate)"),
        ("reroot_profile_formula", "Lemma 5.2"),
        ("reroot_profile_strict", "Theorem 5.3"),
        ("reroot_profiles_differ", "Corollary 5.4 (literal spine)"),
    ]),
    ("Main", "variable {A B : Type*} [Fintype A] [Fintype B]\n", [
        ("tbr_adjacency_from_spr", "Theorem 6.1"),
        ("rooted_tbr_adjacency", "Theorem 6.2"),
    ]),
]


def header(text, name):
    found = re.search(r"^theorem " + re.escape(name) + r"\b", text, re.M)
    if not found:
        raise AssertionError(f"Missing theorem {name}")
    end = text.index(" := by", found.start())
    return text[found.start():end]


def explicit_arguments(signature):
    """Names in the top-level explicit binders, before the result colon."""
    stack, args, start = [], [], None
    for i, ch in enumerate(signature):
        if ch == ":" and not stack:
            break
        if ch in "({[":
            if not stack and ch == "(":
                start = i + 1
            stack.append(ch)
        elif ch in ")}]":
            old = stack.pop()
            if not stack and old == "(":
                args.extend(signature[start:i].split(":", 1)[0].split())
    return args


def render():
    defs = (ROOT / "TBRAdjacency" / "Defs.lean").read_text()
    start = defs.index("-- BEGIN SHARED DEFINITIONS")
    end = defs.index("-- END SHARED DEFINITIONS") + len("-- END SHARED DEFINITIONS")
    shared = defs[start:end]
    challenge = """import Mathlib

/-! Independent statements of every numbered new result of the paper.
Only the theorem placeholders below contain intentional `sorry` terms.
The final target explicitly assumes the published split/SPR certificates and
the graph-to-block rank-one bridge. It proves a genuine exposed edge, including
endpoint distinctness and occurrence. The Challenge imports no solution code.
The ordinary unrooted-graph interpretation is explained in the manuscript.
-/

""" + shared + "\n\nnamespace TBRAdjacencyChallenge\n\nopen TBRAdjacency\n\n"
    solution = """import TBRAdjacency.Main

/-! Source-reviewed, uncompiled proofs of the independent Challenge statements.
This module must never import the Challenge, whose definitions occupy the same
namespace in its separate comparator environment. No proof holes occur here.
-/

namespace TBRAdjacencyChallenge

open TBRAdjacency

"""
    targets = []
    for module, variables, names in GROUPS:
        source = (ROOT / "TBRAdjacency" / f"{module}.lean").read_text()
        section = f"section {module}\n\n" + variables + "\n"
        challenge += section
        solution += section
        for name, label in names:
            statement = header(source, name)
            comment = f"/-- {label}; exact manuscript statement in the formal model. -/\n"
            challenge += comment + statement + " := by\n  sorry\n\n"
            solution += comment + statement + " := by\n  exact TBRAdjacency." + name
            args = explicit_arguments(statement)
            solution += (" " + " ".join(args) if args else "") + "\n\n"
            targets.append((name, label))
        challenge += f"end {module}\n\n"
        solution += f"end {module}\n\n"
    challenge += "end TBRAdjacencyChallenge\n"
    solution += "end TBRAdjacencyChallenge\n"
    comparator = {
        "challenge_module": "TBRAdjacency.Challenge",
        "solution_module": "TBRAdjacency.Solution",
        "theorem_names": [f"TBRAdjacencyChallenge.{n}" for n, _ in targets],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        "Challenge.lean": challenge,
        "Solution.lean": solution,
        "comparator.json": json.dumps(comparator, indent=2) + "\n",
    }, targets


def strip_comments(text):
    text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def main():
    check = "--check" in sys.argv[1:]
    if any(a != "--check" for a in sys.argv[1:]):
        raise SystemExit("usage: build_interface.py [--check]")
    outputs, targets = render()
    DEST.mkdir(parents=True, exist_ok=True)
    for name, text in outputs.items():
        path = DEST / name
        if check:
            assert path.read_text() == text, f"Stale {path}; rerun without --check"
        else:
            path.write_text(text)
    sources = list((ROOT / "TBRAdjacency").glob("*.lean")) + [DEST / "Solution.lean"]
    for path in sources:
        assert not re.search(r"\b(sorry|admit|axiom)\b", strip_comments(path.read_text())), path
    ch = (DEST / "Challenge.lean").read_text()
    assert re.findall(r"^import (.+)$", ch, re.M) == ["Mathlib"]
    assert len(re.findall(r"\bsorry\b", strip_comments(ch))) == len(targets)
    print(f"PASS: {len(targets)} exact statement pairs; literal definitions; independent Challenge;")
    print(f"      {len(sources)} library/Solution modules without proof holes or new axiom declarations.")
    print("Source alignment only; Lean elaboration, kernel checking, Comparator and NanoDa not run.")


if __name__ == "__main__":
    main()
