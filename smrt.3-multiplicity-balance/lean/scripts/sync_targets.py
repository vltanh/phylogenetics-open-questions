#!/usr/bin/env python3
"""Generate/check independent definitions, target statements and audit commands.

This is a source synchronization check. It does not elaborate or compile Lean.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Weights", "twice_imbalance", "p q", "Total variation identity"),
    ("Weights", "pooled_margin_bound", "p q u g gamma D hu hg", "Sharp robustness: lower bound"),
    ("Weights", "sharp_margin", "p q gamma D", "Sharp robustness: attained equality"),
    ("Weights", "strict_robustness_iff", "p q gamma D h", "Sharp robustness: strict threshold"),
    ("Integration", "msc_pair_integral", "hh t", "MSC marginal: actual exponential integral"),
    ("MSC", "base_physical", "b", "Two-rate MSC: terminal mismatch"),
    ("MSC", "cross_physical", "b f", "Two-rate MSC: cross mismatch"),
    ("MSC", "chosen_reversal_bound", "p q hf", "Two-rate MSC: reversal bound"),
    ("MSC", "constructive_reversal", "p q h", "Two-rate MSC: every imbalance has a witness"),
    ("MSC", "universal_preservation_iff", "p q", "Universal preservation iff common weights"),
    ("MSC", "common_weight_repair", "p h hh t f hf", "Common-weight repair for arbitrary positive rates"),
    ("Multiplicity", "rank_one_iff_separable", "counts hc", "Count characterization: rank one iff separable"),
    ("Multiplicity", "balance_characterization", "hS counts lengths hc hk", "Count characterization: balance iff separable"),
    ("Multiplicity", "universal_count_characterization", "hS counts lengths hc hk", "Count characterization: universal MSC safety"),
    ("Pooling", "all_individual_score_contraction", "x y z score", "Exact all-individual score contraction"),
    ("Pooling", "tensor_count_total", "x y z", "Contraction: exact normalization"),
    ("Pooling", "weighted_locus_contraction", "x y z weights score", "Contraction across heterogeneous loci"),
    ("Pooling", "tensor_multiplication_count", "", "Contraction: two products per tensor cell"),
    ("Pooling", "cfn_likelihood_contrast", "a b c d A B C", "Clock-CFN likelihood contrast"),
    ("Pooling", "cfn_likelihood_dominance", "a b c d A B C hbc hC hBC", "Clock-CFN likelihood dominance"),
    ("Concentration", "repaired_triple_error_bound", "X w hi hm hb hG hmean", "Independent-locus finite-sample bound"),
    ("Concentration", "simultaneous_repaired_error_bound", "X w G hi hm hb hG hmean", "Simultaneous finite-sample bound"),
]
CONTEXT = {
    "Weights": "variable {L : Type*} [Fintype L]\n",
    "MSC": "variable {L : Type*} [Fintype L]\n",
    "Multiplicity": "variable {S L : Type*} [Fintype L] [Nonempty L]\n",
    "Concentration": "variable {Ω L : Type*} [MeasurableSpace Ω] [Fintype L]\n    {μ : Measure Ω} [IsProbabilityMeasure μ]\n",
}


def generated():
    defs = (ROOT / "MultiplicityBalance/Defs.lean").read_text()
    common = ("\nnamespace MultiplicityBalanceChallenge\n\n"
              "open MultiplicityBalance MeasureTheory ProbabilityTheory Set\n"
              "open scoped BigOperators\n\n")
    challenge = defs + common
    solution = ("import MultiplicityBalance.Concentration\n\n"
                "set_option autoImplicit false\n\nnoncomputable section\n" + common)
    for module, name, args, _ in TARGETS:
        src = (ROOT / f"MultiplicityBalance/{module}.lean").read_text()
        match = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? := by", src, re.M)
        if match is None:
            raise ValueError(f"missing declaration {module}.{name}")
        header = match.group(0).removesuffix(" := by")
        section = "section\n\n" + CONTEXT.get(module, "") + "\n"
        challenge += section + header + " := by\n  sorry\n\nend\n\n"
        proof = f"  exact MultiplicityBalance.{name} {args}".rstrip()
        solution += section + header + f" := by\n{proof}\n\nend\n\n"
    challenge += "end MultiplicityBalanceChallenge\n"
    solution += "end MultiplicityBalanceChallenge\n"
    config = {
        "challenge_module": "MultiplicityBalance.Challenge",
        "solution_module": "MultiplicityBalance.Solution",
        "theorem_names": ["MultiplicityBalanceChallenge." + n for _, n, _, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import MultiplicityBalance.Concentration\n\n" + "\n".join(
        "#print axioms MultiplicityBalance." + n for _, n, _, _ in TARGETS) + "\n"
    return {
        ROOT / "palomar/MultiplicityBalance/Challenge.lean": challenge,
        ROOT / "palomar/MultiplicityBalance/Solution.lean": solution,
        ROOT / "palomar/MultiplicityBalance/comparator.json": json.dumps(config, indent=2) + "\n",
        ROOT / "scripts/Audit.lean": audit,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, content in generated().items():
        if args.check:
            assert path.read_text() == content, f"out of sync: {path}"
        else:
            path.write_text(content)
    paths = list((ROOT / "MultiplicityBalance").glob("*.lean"))
    paths.append(ROOT / "palomar/MultiplicityBalance/Solution.lean")
    for path in paths:
        source = re.sub(r"/\-[\s\S]*?\-/|--[^\n]*", "", path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom)\b", source), path
    print(f"PASS: {len(TARGETS)} matching targets and contexts; exact shared definitions; no proof-library admissions")


if __name__ == "__main__":
    main()
