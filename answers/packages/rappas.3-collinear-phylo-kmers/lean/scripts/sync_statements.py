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
    ("TreeModel", "kernel_positive", "a b"),
    ("TreeModel", "kernel_stochastic", "a"),
    ("TreeModel", "kernel_composition", "a b"),
    ("TreeModel", "reference_mass_positive", "a b c"),
    ("TreeModel", "reference_mass_stochastic", ""),
    ("TreeModel", "midpoint_marginal", "a b c"),
    ("TreeModel", "leaf_marginal", "a b c"),
    ("TreeModel", "joint_other_ghosts_marginal", "a b c z u x"),
    ("TreeModel", "joint_leaf_marginal", "a b c x"),
    ("TreeModel", "joint_midpoint_marginal", "a b c u"),
    ("TreeModel", "joint_stochastic", ""),
    ("TreeModel", "joint_swap", "a b c z u v x y"),
    ("TreeModel", "reference_mass_swap", "a b c"),
    ("TreeModel", "posterior_stochastic", "leaf a b c"),
    ("TreeModel", "posterior_background", "leaf x"),
    ("TreeModel", "posterior_X", "leaf x"),
    ("TreeModel", "posterior_Y", "leaf x"),
    ("TreeModel", "rows_positive", "leaf x"),
    ("TreeModel", "rows_stochastic", "leaf"),
    ("TreeModel", "window_coordinates", "k b r t"),
    ("TreeModel", "window_column_shape", "leaf branch k b r t x"),
    ("TreeModel", "paired_swap_parity", "m b"),
    ("TreeModel", "paired_swap_involution", "m b"),
    ("TreeModel", "marker_swap", "leaf m b x"),
    ("TreeModel", "block_window_swap", "leaf m k b r word"),
    ("TreeModel", "both_ghost_databases_equal", "m k word"),
    ("TreeModel", "any_vote_aggregation_ties", "m k words aggregate"),
    ("StatisticalRisk", "bayes_le_decision", "p q decision"),
    ("StatisticalRisk", "bayes_decision_attains", "p q"),
    ("StatisticalRisk", "constant_decision_risk", "p q hp hq b"),
    ("StatisticalRisk", "independent_tie_risk", "p q hp hq α hα"),
    ("StatisticalRisk", "common_factor_risk", "p q s hs"),
    ("StatisticalRisk", "pair_masses", ""),
    ("StatisticalRisk", "pair_bayes_risk", ""),
    ("StatisticalRisk", "pair_strict_gain", ""),
    ("StatisticalRisk", "repeated_masses", "m"),
    ("StatisticalRisk", "background_likelihood_mass", "n"),
    ("StatisticalRisk", "full_read_masses", "m n"),
    ("StatisticalRisk", "full_read_risk", "m n"),
    ("StatisticalRisk", "repeated_one_risk", ""),
    ("StatisticalRisk", "full_read_one_pair_risk", "n"),
    ("StatisticalRisk", "budget_certificate", "a"),
    ("StatisticalRisk", "pair_envelope_certificate", "x"),
    ("StatisticalRisk", "repeated_envelope_certificate", "m word"),
    ("StatisticalRisk", "min_le_envelope", "p q c h"),
    ("StatisticalRisk", "repeated_envelope_mass", "m"),
    ("StatisticalRisk", "repeated_risk_bound", "m"),
    ("StatisticalRisk", "full_read_risk_bound", "m n"),
    ("StatisticalRisk", "full_read_strict_gain", "m n hm"),
    ("StatisticalRisk", "tied_vote_risk", "m n b"),
    ("Saturation", "iid_total", "p N"),
    ("Saturation", "event_complement", "p E"),
    ("Saturation", "event_mono", "p E F h"),
    ("Saturation", "event_union_bound", "p E"),
    ("Saturation", "iid_restrict", "p E N sample"),
    ("Saturation", "iid_event_all", "p E N"),
    ("Saturation", "iid_misses", "p hp t N"),
    ("Saturation", "coupon_failure", "p hp target a ha N"),
    ("Saturation", "ref_prob_total", ""),
    ("Saturation", "ref_prob_unanimous", "a"),
    ("Saturation", "posterior_cap", "leaf a b c x"),
    ("Saturation", "posterior_unanimous", "a"),
    ("Saturation", "col_posterior_total", "leaf branch c"),
    ("Saturation", "flat_column_at", "k N hk A b t"),
    ("Saturation", "full_database_cap", "branch n k A w"),
    ("Saturation", "covered_saturates", "k N hk A hA"),
    ("Saturation", "unanimous_block_mass", "k w"),
    ("Saturation", "reference_sample_total", "k N"),
    ("Saturation", "uncovered_probability", "k N"),
    ("Saturation", "saturation_probability", "k N hk"),
    ("Saturation", "conditional_read_total", "branch k N A"),
    ("Saturation", "joint_reference_marginal", "branch k N A"),
    ("Saturation", "joint_read_total", "branch k N"),
    ("Saturation", "decision_event_lower", "p q r E decision tie hp hq hd"),
    ("Saturation", "tied_saturation_risk", "k N hk decision tie hd"),
    ("Saturation", "joint_read_product", "branch k N z"),
    ("Saturation", "site_envelope_certificate", "c a"),
    ("Saturation", "site_envelope_total", ""),
    ("Saturation", "product_envelope", "p q c h"),
    ("Saturation", "sample_envelope_certificate", "k N z"),
    ("Saturation", "sample_envelope_total", "k N"),
    ("Saturation", "unconditional_bayes_bound", "k N"),
    ("DatabaseRisk", "column_swap_identities", "c"),
    ("DatabaseRisk", "alignment_swap_identities", "k N A"),
    ("DatabaseRisk", "flat_column_swap", "k N A j"),
    ("DatabaseRisk", "database_swap", "k N A branch w"),
    ("DatabaseRisk", "saturation_swap", "k N A"),
    ("DatabaseRisk", "joint_read_swap", "k N z branch"),
    ("DatabaseRisk", "invariant_event_risk", "e p q E decision hp hq hE hd"),
    ("DatabaseRisk", "swap_invariant_saturation_risk", "k N hk decision hd"),
    ("DatabaseRisk", "database_query_risk", "k N hk rule"),
]
# Correct the first target's explicit proof arguments (the site is implicit).
TARGETS[0] = ("Main", "fresh_after", "hab hp")


def definitions():
    copies = {}
    previous = "Mathlib"
    for file, marker in [("Defs", "SHARED"), ("Counterexample", "COUNTEREXAMPLE"),
                         ("TreeModel", "TREE"), ("StatisticalRisk", "RISK"),
                         ("Saturation", "SATURATION"), ("DatabaseRisk", "DATABASE_RISK")]:
        text = (ROOT / "Collinear" / f"{file}.lean").read_text()
        start, end = f"-- BEGIN {marker} DEFINITIONS", f"-- END {marker} DEFINITIONS"
        assert text.count(start) == text.count(end) == 1
        chunk = text[text.index(start):text.index(end) + len(end)]
        prefix = "import " + previous + "\n\n"
        if marker not in ("SHARED", "COUNTEREXAMPLE"):
            prefix += "open scoped NNReal\n\n"
        copies["Statement" + file + ".lean"] = prefix + chunk + "\n"
        previous = "Collinear.Statement" + file
    return copies


def header(module, name):
    text = (ROOT / "Collinear" / f"{module}.lean").read_text()
    match = re.search(r"\btheorem " + re.escape(name) + r"\b", text)
    assert match, name
    stop = text.index(" := by", match.start())
    return text[match.start():stop]


def render():
    common = ("\nnoncomputable section\nnamespace CollinearChallenge\n"
              "open Collinear Collinear.JC\nopen scoped Classical\n\n")
    challenge = "import Collinear.StatementDatabaseRisk\nopen scoped NNReal\n" + common
    solution = "import Collinear.Main\nimport Collinear.DatabaseRisk\n" + common.replace(
        "noncomputable section\n", "noncomputable section\nopen scoped NNReal\n\n")
    for module, name, args in TARGETS:
        declaration = header(module, name)
        challenge += declaration + " := by\n  sorry\n\n"
        namespace = "Collinear" if module in ("Main", "Counterexample") else "Collinear.JC"
        solution += declaration + f" := by\n  exact {namespace}.{name} {args}".rstrip() + "\n\n"
    challenge += "end CollinearChallenge\n"
    solution += "end CollinearChallenge\n"
    comparator = {
        "challenge_module": "Collinear.Challenge", "solution_module": "Collinear.Solution",
        "theorem_names": [f"CollinearChallenge.{name}" for _, name, _ in TARGETS],
        "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {**definitions(), "Challenge.lean": challenge, "Solution.lean": solution,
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
    print(f"{len(TARGETS)} target signatures and six definition blocks synchronized; proof sources have no admissions.")
    print("Source comparison passed.")


if __name__ == "__main__":
    main()
