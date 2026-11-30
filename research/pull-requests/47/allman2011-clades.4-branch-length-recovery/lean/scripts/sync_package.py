#!/usr/bin/env python3
"""Copy canonical definitions and exact target signatures; never invokes Lean."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("RootProcess", "safe_ratio_formula", "n", "Lemma 1: counted safe-pair ratio"),
    ("RootProcess", "root_survival_formula", "n", "Lemma 1: root survival recurrence solution"),
    ("RootProcess", "root_survival_pos", "n", "Lemma 1: positive root survival"),
    ("RootProcess", "root_lineage_count", "b s", "Proposition 2: actual root lineage count"),
    ("RootProcess", "root_weight_formula", "s hbase b", "Proposition 2: mixture weight"),
    ("RootProcess", "merged_cherry_blocks_deletion", "s anchor i", "Proposition 2: actual tip-set incompatibility"),
    ("Boundary", "bernoulli_total", "x", "Proposition 2: Bernoulli normalization"),
    ("Boundary", "bernoulli_nonneg", "x hx b", "Proposition 2: Bernoulli nonnegativity"),
    ("LocalSlopes", "subset_deletion_expectation", "s I x", "Proposition 2: subset expectation identity"),
    ("LocalSlopes", "root_weight_kingman", "s hbase b", "Lemma 3: rational root weight"),
    ("LocalSlopes", "kingman_inside_slope", "K a hK", "Lemma 3: exact selected vertex difference"),
    ("LocalSlopes", "kingman_outside_slope", "K a hK", "Lemma 3: exact unselected vertex difference"),
    ("LocalSlopes", "recovery_constant_pos", "r s hr hs", "Lemma 3: positive recovery constant"),
    ("LocalSlopes", "scalar_inside_lower_bound", "r s hr hs K a hK hupper hnum", "Lemma 3: uniform scalar lower bound"),
    ("LocalSlopes", "subset_vertex_inside", "s hs I j hj b hb", "Lemma 3: selected subset vertex bound"),
    ("LocalSlopes", "subset_vertex_outside", "s hs I j hj b hb", "Lemma 3: unselected subset vertex bound"),
    ("RawRecovery", "finite_coordinate_comparison", "F x y d hstep", "Lemma 4: finite coordinate telescope"),
    ("RawRecovery", "subset_coordinate_comparison", "f c hinc hdec x y hx hy I hI hO", "Lemma 4: signed subset comparison"),
    ("CoordinateSlopes", "bernoulli_extension_difference", "f x j a b", "Lemma 4: exact coordinate decomposition"),
    ("CoordinateSlopes", "subset_coordinate_increase", "s hs I j hj x hx a b hab", "Lemma 4: selected coordinate lower bound"),
    ("CoordinateSlopes", "subset_coordinate_decrease", "s hs I j hj x hx a b hab", "Lemma 4: unselected coordinate monotonicity"),
    ("RawRecovery", "subset_slopes_l1_inverse", "f c hinc hdec x y hx hy", "Theorem 5: generic finite sign partition"),
    ("CoordinateSlopes", "raw_deletion_l1_inverse", "s hs x y hx hy", "Theorem 5: concrete global inverse bound"),
    ("CoordinateSlopes", "raw_deletion_injective", "s hs hr x y hx hy heq", "Theorem 5: closed-cube injectivity"),
    ("CoordinateSlopes", "raw_positive_lengths_identified", "s hs hr t u ht hu heq", "Theorem 5: actual positive coalescent lengths"),
    ("CoordinateSlopes", "raw_residual_certificate", "s hs hr x y hx hy", "Corollary 6: residual certificate"),
    ("Boundary", "bernoulli_moment", "x i", "Proposition 7: actual Bernoulli marginal"),
    ("Boundary", "positive_reweighting_zero_iff", "w p hw hp", "Proposition 7: positive reweighting preserves zero mass"),
    ("Boundary", "weighted_normalizer_pos", "w hw x hx", "Proposition 7: weighted normalization is positive"),
    ("Boundary", "weighted_mean_zero_iff", "w hw x hx i", "Proposition 7: zero endpoint"),
    ("Boundary", "weighted_mean_one_iff", "w hw x hx i", "Proposition 7: one endpoint"),
]


def outputs():
    definitions = (ROOT / "CladeLengths/Defs.lean").read_text()
    preamble = definitions.rsplit("end CladeLengths", 1)[0]
    preamble = preamble.replace("namespace CladeLengths", "namespace CladeLengthsChallenge")
    preamble += "\nvariable {ι : Type*} [Fintype ι] [DecidableEq ι]\n\n"
    challenge = [preamble]
    solution = [preamble.replace("import Mathlib", "import CladeLengths.Main", 1)]
    audit = ["import CladeLengths.Main\n\n-- Future audit script only; not executed.\n"]
    for module, name, args, paper in TARGETS:
        source = (ROOT / f"CladeLengths/{module}.lean").read_text()
        match = re.search(r"^theorem " + re.escape(name) + r"\b", source, re.M)
        if match is None:
            raise ValueError(f"Missing theorem {name}")
        start = match.start()
        end = start + re.search(r"\s:=\s", source[start:]).start()
        signature = source[start:end]
        challenge.append(f"/-- {paper}. -/\n{signature} := by\n  sorry\n\n")
        solution.append(f"/-- {paper}; source-reviewed, uncompiled. -/\n{signature} := by\n  exact CladeLengths.{name} {args}\n\n")
        audit.append(f"#print axioms CladeLengths.{name}\n")
    challenge.append("end CladeLengthsChallenge\n")
    solution.append("end CladeLengthsChallenge\n")
    config = {
        "challenge_module": "CladeLengths.Challenge",
        "solution_module": "CladeLengths.Solution",
        "theorem_names": [f"CladeLengthsChallenge.{name}" for _, name, _, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    base = ROOT / "palomar/CladeLengths"
    return {base / "Challenge.lean": "".join(challenge),
            base / "Solution.lean": "".join(solution),
            base / "comparator.json": json.dumps(config, indent=2) + "\n",
            ROOT / "scripts/Audit.lean": "".join(audit)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, content in outputs().items():
        if args.check:
            if not path.exists() or path.read_text() != content:
                raise SystemExit(f"Stale generated file: {path}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    print(f"{'Checked' if args.check else 'Generated'} {len(TARGETS)} source-aligned targets; Lean not run.")


if __name__ == "__main__":
    main()
