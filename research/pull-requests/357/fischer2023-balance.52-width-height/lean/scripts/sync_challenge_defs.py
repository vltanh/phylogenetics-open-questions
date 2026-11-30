#!/usr/bin/env python3
"""Regenerate or byte-check the independent Palomar statements and proof wrappers.

The Challenge imports Mathlib only. Its definitions and exact target types are
copied deterministically from source, without importing the proof library.
Only Challenge contains deliberate target holes. Solution imports the complete
proof library and restates the same target signatures with exact proof terms.
This is a source consistency check, not Lean compilation or kernel validation.
"""
from pathlib import Path
import argparse
import json
import re

LEAN = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Capacity", "height_add_one_le_leaves", "t", "Theorem 2, supporting height bound"),
    ("Capacity", "leaves_le_height_capacity", "t", "Theorem 4, supporting capacity bound"),
    ("Capacity", "leaf_capacity", "t h k ht kh", "Lemma 1, upper capacity"),
    ("Capacity", "grow_preserving_frontier", "t h k ht kh room", "Lemma 1, allowed split"),
    ("Capacity", "fill_preserving_frontier", "t h k extra ht kh", "Lemma 1, every intermediate budget"),
    ("Capacity", "trim_depth_loss", "t d", "Theorem 2, necessary depth loss"),
    ("Capacity", "minimum_frontier_at_height", "k j pos fits", "Theorem 2, minimum seed"),
    ("Capacity", "stretch_spec", "t e", "Theorem 2, stretching the seed"),
    ("Capacity", "exact_height_frontier", "n h k j pos kh", "Theorem 2, exact feasibility"),
    ("Extrema", "top_feasible", "k n lo", "Lemma 3, feasibility"),
    ("Extrema", "feasible_le_top", "k n j pos fits budget", "Lemma 3, maximality"),
    ("Extrema", "top_large", "k n lo", "Lemma 3, large frontier"),
    ("Extrema", "top_has_capacity", "k n lo hi", "Lemma 3, height capacity"),
    ("Extrema", "simultaneous_extrema", "k n lo hi", "Theorem 4, simultaneous attainment"),
    ("Extrema", "binary_ratio_maximum", "n many", "Theorem 4, complete binary maximum"),
    ("Extrema", "ratio_eq_iff", "k n lo hi t nt", "Theorem 4, every maximizer"),
    ("Extrema", "ratio_maximizers_last_levels", "k n lo hi t nt", "Theorem 4, last two levels"),
    ("Extrema", "penultimate_peak", "k n lo t at", "Theorem 4, penultimate restriction"),
    ("General", "arbitrary_ratio_maximum", "n many", "Theorem 5, arbitrary trees"),
    ("General", "height_one_iff_star", "h t many", "Theorem 5, unique star shape"),
    ("General", "ratio_recursion", "h children", "Theorem 6, symmetric recursion"),
    ("General", "ratio_leaf_state", "h", "Theorem 6, leaf state"),
    ("General", "ratio_zero_state", "", "Theorem 6, zero ambient bound"),
    ("General", "no_summary_recursion", "", "Theorem 6, scalar obstruction"),
    ("General", "ratio_shape_invariant", "same", "Section 1, unlabelled binary shapes"),
    ("General", "profile_reports_height", "h t", "Theorem 6, actual height"),
    ("General", "profile_reports_ratio", "h t", "Theorem 6, requested statistic"),
]


def shared(text):
    return text.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split(
        "-- END SHARED DEFINITIONS", 1)[0].rstrip() + "\n"


def outputs():
    base = (LEAN / "MaximumWidth/Defs.lean").read_text()
    imports = "\n".join(re.findall(r"^public import .+$", base, re.M))
    imports += "\npublic import Mathlib.Data.Rat.Cast.Order\n"
    frontier = (LEAN / "MaximumWidth/Frontiers.lean").read_text()
    live = frontier[frontier.index("def live :"):frontier.index("/-- Leaves at or above")]
    shapes = (LEAN / "MaximumWidth/Shape.lean").read_text()
    shape = shapes[shapes.index("inductive SameShape :"):shapes.index("theorem shape_invariance")]
    bodies = {m: (LEAN / f"WidthHeight/{m}.lean").read_text()
              for m in ("Capacity", "Extrema", "General")}
    challenge = "module\n\n" + imports + "\n"
    challenge += "/-! Independent statements for question fischer2023-balance.52.\n"
    challenge += "The target holes below are intentional. No proof-library import is permitted.\n"
    challenge += "Source-reviewed draft; no kernel verification has been performed. -/\n\n"
    challenge += "@[expose] public section\n\n" + shared(base)
    challenge += "\nnamespace MaximumWidth\n" + live + shape + "end MaximumWidth\n"
    challenge += "\nnamespace WidthHeight\nopen MaximumWidth\n\n"
    challenge += "\n".join(shared(bodies[m]) for m in bodies)
    challenge += "\nend WidthHeight\n\nnamespace WidthHeightChallenge\nopen MaximumWidth WidthHeight\n\n"
    solution = "module\n\npublic import WidthHeight.Main\n\n@[expose] public section\n"
    solution += "namespace WidthHeightChallenge\nopen MaximumWidth WidthHeight\n\n"
    for module, name, args, label in TARGETS:
        pattern = rf"^theorem {re.escape(name)}\b[\s\S]*? := by"
        match = re.search(pattern, bodies[module], re.M)
        if not match:
            raise ValueError(f"missing source signature: {name}")
        signature = match.group(0).removesuffix(" := by")
        doc = f"/-- {label}. -/\n"
        challenge += doc + signature + " := by\n  sorry\n\n"
        solution += doc + signature + f" := by\n  exact WidthHeight.{name} {args}\n\n"
    challenge += "end WidthHeightChallenge\n"
    solution += "end WidthHeightChallenge\n"
    config = {
        "challenge_module": "WidthHeight.Challenge",
        "solution_module": "WidthHeight.Solution",
        "theorem_names": [f"WidthHeightChallenge.{name}" for _, name, _, _ in TARGETS],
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
    out = LEAN / "palomar/WidthHeight"
    out.mkdir(parents=True, exist_ok=True)
    for name, contents in outputs().items():
        dest = out / name
        if args.check:
            if not dest.exists() or dest.read_text() != contents:
                raise SystemExit(f"out-of-sync generated file: {dest}")
        else:
            dest.write_text(contents)
    print(f"{'Checked' if args.check else 'Wrote'} {len(TARGETS)} independent target statements.")


if __name__ == "__main__":
    main()
