#!/usr/bin/env python3
"""Synchronize an independent Challenge and matching Solution; no Lean build.

Definitions are copied from Defs.lean. Challenge imports Mathlib only and never
imports a proof module. Every target header is copied byte for byte from the
library. In --check mode, no generated file is changed.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "palomar/RstarRobustness"
TARGETS = [
    ("Generator", "generator_contrast", "d c m x i j", "Lemma 2.1: transient contrast"),
    ("Generator", "absorption_contrast", "c x i j", "Lemma 2.1: absorption contrast"),
    ("Generator", "mass_conservation", "d c m x", "Lemma 2.1: mass conservation"),
    ("Generator", "epoch_contrast", "h hk i j t", "Theorem 2.2: homogeneous epoch"),
    ("Generator", "homogeneous_law", "h hk hz t", "Corollary 2.3: terminal topology law"),
    ("Generator", "physical_epoch_valid", "hd hc hm ht hk", "Lemma 3.1: admissible coefficients"),
    ("Epochs", "evolve_formula", "xs u v", "Theorem 3.2: finite epoch composition"),
    ("Epochs", "bias_append", "xs ys", "Theorem 3.2: concatenation"),
    ("Epochs", "bias_bounds", "h", "Theorem 3.2: bias lies in [0,1]"),
    ("Epochs", "epoch_swap", "pre post a b", "Theorem 3.3: exact adjacent exchange"),
    ("Epochs", "sorted_minimal", "", "Theorem 3.3: minimum over all permutations"),
    ("Epochs", "sorted_maximal", "", "Theorem 3.3: maximum over all permutations"),
    ("Geometry", "triangle_simplex", "truth hs0 hs1 hb0 hb1 hv", "Theorem 4.1: probability validity"),
    ("Geometry", "image_iff_triangle", "truth s b q", "Theorem 4.1: complete image"),
    ("Geometry", "image_iff_bounds", "hsb q", "Theorem 4.1: inverse and membership"),
    ("Geometry", "margin_identity", "truth j hj s b w", "Theorem 4.2: exact margin"),
    ("Geometry", "sharp_margin_bound", "hj hs hb hw", "Theorem 4.2: uniform margin bound"),
    ("Geometry", "sharp_margin_attained", "hj s b", "Theorem 4.2: sharpness"),
    ("Geometry", "uniform_robustness_iff", "truth hs hb", "Theorem 4.2: sharp R* criterion"),
    ("Geometry", "pair_image_intersection", "hs0 hs1 hb0", "Theorem 4.3: two-truth ambiguity"),
    ("Geometry", "triple_image_intersection", "hs0 hs1 hb0", "Theorem 4.3: three-truth ambiguity"),
    ("Geometry", "two_truth_error_bound", "hd", "Corollary 4.4: two-truth lower bound"),
    ("Geometry", "three_truth_error_bound", "hd", "Corollary 4.4: three-truth lower bound"),
]


def expected_files():
    defs = (ROOT / "RstarRobustness/Defs.lean").read_text()
    shared = defs.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]
    challenge = "import Mathlib\n\nnoncomputable section\n\n" + shared
    challenge += "\nnamespace RstarRobustnessChallenge\nopen RstarRobustness\n\n"
    solution = "import RstarRobustness.Main\n\nnoncomputable section\n\nnamespace RstarRobustnessChallenge\nopen RstarRobustness\n\n"
    for module, name, args, source in TARGETS:
        source_text = (ROOT / f"RstarRobustness/{module}.lean").read_text()
        start = re.search(r"^theorem " + re.escape(name) + r"\b", source_text, re.M)
        if start is None:
            raise ValueError(f"missing target {module}.{name}")
        end = source_text.index(":=", start.start())
        header = source_text[start.start():end].rstrip()
        challenge += f"/-- {source}. Deliberate independent challenge hole. -/\n{header} := by\n  sorry\n\n"
        solution += f"/-- {source}. -/\n{header} := by\n  exact RstarRobustness.{name}" + (" " + args if args else "") + "\n\n"
    challenge += "end RstarRobustnessChallenge\n"
    solution += "end RstarRobustnessChallenge\n"
    comparator = {
        "challenge_module": "RstarRobustness.Challenge",
        "solution_module": "RstarRobustness.Solution",
        "theorem_names": ["RstarRobustnessChallenge."+x[1] for x in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import RstarRobustness.Main\n\n" + "\n".join(
        "#print axioms RstarRobustness."+x[1] for x in TARGETS) + "\n"
    return {DEST/"Challenge.lean": challenge, DEST/"Solution.lean": solution,
            DEST/"comparator.json": json.dumps(comparator, indent=2)+"\n",
            ROOT/"scripts/Audit.lean": audit}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, text in expected_files().items():
        if args.check:
            assert path.read_text() == text, f"out of sync: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    for path in (ROOT/"RstarRobustness").glob("*.lean"):
        # Strip comments before checking proof holes/custom axioms.
        body = re.sub(r"/\-.*?\-/", "", path.read_text(), flags=re.S)
        body = re.sub(r"--[^\n]*", "", body)
        assert not re.search(r"\b(sorry|admit|axiom)\b", body), path
    print(f"PASS: {len(TARGETS)} exact target headers; independent definitions synchronized; no source proof holes.")
    print("Lean elaboration, axiom-dependency audit, Comparator and kernel checks were not run.")


if __name__ == "__main__":
    main()
