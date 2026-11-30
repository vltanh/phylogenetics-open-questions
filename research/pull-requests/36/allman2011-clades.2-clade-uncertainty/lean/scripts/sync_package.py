#!/usr/bin/env python3
"""Generate/check independent copied definitions and identical target signatures.

This is a textual fidelity check. It does not run Lean or the comparator.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Invariant", "invariant_eq_clade_score", "H A C a b ha hb hab dis", "Theorem 1: original invariant identity"),
    ("Chains", "hit_chain", "H lam A C nonempty a b D E hd he", "Theorem 1: selected clades form a chain"),
    ("Chains", "opposite_hits_impossible", "H lam A C nonempty a b D E hd he", "Theorem 1: opposite chains cannot coexist"),
    ("Chains", "hit_count_bound", "H lam A C nonempty a b ha hb", "Theorem 1: chain length bound"),
    ("Chains", "clade_score_bound", "H lam A C nonempty a b ha hb", "Theorem 1: signed score bound"),
    ("Swapping", "clade_score_prefix", "P H A C nonempty a b ha hb prefix", "Theorem 2: prefix neutrality"),
    ("Swapping", "expanded_contrast", "blocks disjoint nonempty H A C i j a b ha hb", "Theorem 2: expanded score bridge"),
    ("Swapping", "expanded_block_swap", "blocks disjoint nonempty H A C i j a b ha hb hi hj", "Theorem 2: whole-block action"),
    ("Laws", "expanded_same_block_zero", "blocks disjoint nonempty H A C i a b ha hb", "Theorem 2: one entering lineage"),
    ("Laws", "expanded_law_symmetric", "blocks disjoint nonempty H A C i j a b ha hb hi hj p e hp action r", "Theorem 3: symmetric finite block law"),
    ("Laws", "first_moment_zero", "p z e hp hz", "Theorem 3: zero mean"),
    ("Laws", "mixture_mass_symmetric", "w p z symmetric r", "Theorem 3: finite mixtures"),
    ("Laws", "observation_kernel_invariant", "p K e f hp hk ψ", "Theorem 3: observation-kernel condition"),
    ("Laws", "product_sign_mass", "p symmetric a s", "Theorem 4: conditional product signs"),
    ("Laws", "rank_calibration", "t k", "Theorem 4: exact inclusive-tail bound"),
    ("SignDP", "sign_rank_calibration", "xs k", "Theorem 4: signed-sum test"),
    ("SignDP", "ways_correct", "xs s", "Theorem 5: integer recurrence correctness"),
    ("SignDP", "signed_sums_length", "xs", "Theorem 5: sign-vector count"),
    ("SignDP", "signed_sums_mean_zero", "xs", "Theorem 5: conditional first moment"),
    ("SignDP", "signed_sums_second_moment", "xs", "Theorem 5: conditional second moment"),
    ("SignDP", "conditional_variance", "xs", "Theorem 5: uniform conditional variance"),
    ("SignDP", "conditional_mean_variance", "xs", "Theorem 5: variance of the empirical invariant"),
    ("SignDP", "signed_sum_bound", "xs s hs", "Theorem 5: support bound"),
    ("SignDP", "ways_zero_outside_budget", "xs s h", "Theorem 5: finite DP support"),
    ("Counterexample", "examples_are_trees", "", "Proposition 6: actual binary quartet trees"),
    ("Counterexample", "identical_clade_marginals", "", "Proposition 6: every clade marginal agrees"),
    ("Counterexample", "example_zero_means", "", "Proposition 6: both means vanish"),
    ("Counterexample", "example_different_second_moments", "", "Proposition 6: different second moments"),
    ("Counterexample", "example_variances", "", "Proposition 6: exact variances"),
]


def outputs():
    definitions = (ROOT / "CladeUncertainty/Defs.lean").read_text()
    preamble = definitions.rsplit("end CladeUncertainty", 1)[0]
    preamble = preamble.replace("namespace CladeUncertainty", "namespace CladeUncertaintyChallenge")
    preamble += "\nvariable {α ι : Type*} [DecidableEq α] [DecidableEq ι]\n"
    preamble += "variable {Ω : Type*} [Fintype Ω]\n\n"
    challenge, solution = [preamble], [preamble.replace("import Mathlib", "import CladeUncertainty.Main", 1)]
    audit = ["import CladeUncertainty.Main\n\n-- Future check only: this script has not been run.\n"]
    for module, name, args, paper in TARGETS:
        text = (ROOT / f"CladeUncertainty/{module}.lean").read_text()
        match = re.search(r"^theorem " + re.escape(name) + r"\b", text, re.M)
        if match is None:
            raise ValueError(f"missing theorem {name}")
        start = match.start()
        end = start + re.search(r"\s:=\s", text[start:]).start()
        signature = text[start:end]
        challenge.append(f"/-- {paper}. -/\n{signature} := by\n  sorry\n\n")
        call = f"CladeUncertainty.{name}" + (" " + args if args else "")
        solution.append(f"/-- {paper}. Source-reviewed proof draft, uncompiled. -/\n{signature} := by\n  exact {call}\n\n")
        audit.append(f"#print axioms CladeUncertainty.{name}\n")
    challenge.append("end CladeUncertaintyChallenge\n")
    solution.append("end CladeUncertaintyChallenge\n")
    config = {
        "challenge_module": "CladeUncertainty.Challenge",
        "solution_module": "CladeUncertainty.Solution",
        "theorem_names": [f"CladeUncertaintyChallenge.{n}" for _,n,_,_ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    base = ROOT / "palomar/CladeUncertainty"
    return {base / "Challenge.lean": "".join(challenge),
            base / "Solution.lean": "".join(solution),
            base / "comparator.json": json.dumps(config, indent=2)+"\n",
            ROOT / "scripts/Audit.lean": "".join(audit)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args=parser.parse_args()
    for path, content in outputs().items():
        if args.check:
            if not path.exists() or path.read_text()!=content:
                raise SystemExit(f"stale generated file: {path}")
        else:
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(content)
    print(f"{'Checked' if args.check else 'Generated'} {len(TARGETS)} source-aligned targets; Lean not run.")


if __name__=="__main__":
    main()
