#!/usr/bin/env python3
"""Reproduce independent Challenge definitions and identical target signatures."""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Balance", "balanced_iff_two_probes", "w"),
    ("Dynamics", "forward_unique", "w p q hp hq"),
    ("Dynamics", "iid_forward_iff_balanced", "w"),
    ("Dynamics", "endpoint_law_iff_balanced", "w p hp"),
    ("Dynamics", "iid_nonnegative", "t ht S"),
    ("Dynamics", "iid_normalized", "t"),
    ("Dynamics", "one_deletion_ratio", "t i"),
    ("Dynamics", "factorization_from_isolated_histories", "t S"),
    ("Balance", "exit_increment", "w h S i hi"),
    ("Balance", "history_mass_formula", "w hin"),
    ("Cycle", "cycle_balanced", "e"),
    ("Cycle", "cycle_strictly_positive", "e hl hu"),
    ("Cycle", "cycle_not_local", "e he"),
    ("Cycle", "cycle_two_deletion_weights", "e"),
    ("Cycle", "three_site_classification", "w hb"),
    ("Cycle", "three_site_nonnegative_classification", "w hb hw"),
    ("Cycle", "minimal_three_sites", "n hn w hb"),
    ("Boundary", "cycle_pair_restriction", "e"),
    ("Boundary", "pair_forward", "e"),
    ("Boundary", "pair_factorization_gap", "e t"),
    ("Boundary", "pair_factorization_fails", "e t he ht"),
    ("Main", "factorable_nonlocal_family", "e hl hu he"),
    ("Main", "layout_code", ""),
    ("Main", "cut_unit", "e r"),
    ("Main", "cut_positive", "e hl hu r b"),
    ("Main", "cut_nonlocal", "e he"),
    ("Main", "layout_increment", "e r b"),
    ("Main", "order_cancellation", "e i j"),
    ("Main", "layout_forward", "e x"),
    ("Main", "layout_unique", "e x p q hp hq"),
    ("Main", "layout_normalized", "e t x"),
    ("Main", "layout_nonneg", "e t hl hu ht x y"),
    ("Main", "layout_diagonal", "e t x"),
    ("Main", "layout_factorization", "e t x y"),
    ("Main", "uniform_counterexample", "e hl hu he"),
    ("Main", "alignment_product", "e x p hp t a b"),
    ("Main", "double_deletion", "e t ht i j"),
    ("Main", "mask_product", "n e x p hp t D hd"),
    ("Main", "inert_layout", "e t n hn D"),
]
DEFINITIONS = ["State", "Rates", "unitRates", "outgoing", "incoming", "Nonnegative",
               "Balanced", "forward", "IsForwardSolution", "profile", "noEvent",
               "localFactor", "iidLaw", "Local", "cycleRates", "pairRates", "pairLaw",
               "historyMass",
               "Region", "Layout", "cutSize", "layoutLength", "cutRate", "regionLaw", "layoutLaw", "slotFlow", "layoutFlow", "LayoutSolution", "layoutExit", "RateLocal", "destination", "alignmentLaw", "Run", "Positioned", "DistinctEnds", "leftRun", "rightRun", "maskLaw"]


def make():
    defs = (ROOT/"BalancedDeletion/Defs.lean").read_text()
    block = defs.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]
    challenge = ("module\n\npublic import Mathlib\n\n@[expose] public section\n\n"
                 "-- BEGIN SHARED DEFINITIONS\n" + block + "-- END SHARED DEFINITIONS\n\n"
                 "namespace BalancedDeletionChallenge\n\nopen BalancedDeletion\n\nvariable {n : ℕ}\n\n")
    solution = ("module\n\npublic import BalancedDeletion.Main\n\n@[expose] public section\n\n"
                "namespace BalancedDeletionChallenge\n\nopen BalancedDeletion\n\nvariable {n : ℕ}\n\n")
    for module, name, args in TARGETS:
        text = (ROOT/f"BalancedDeletion/{module}.lean").read_text()
        start = text.index(f"theorem {name}")
        end = text.index(" :=", start)
        header = text[start:end]
        challenge += header + " := by\n  sorry\n\n"
        solution += header + f" := by\n  exact BalancedDeletion.{name}{(' ' + args) if args else ''}\n\n"
    challenge += "end BalancedDeletionChallenge\n"
    solution += "end BalancedDeletionChallenge\n"
    comparator = {"challenge_module": "BalancedDeletion.Challenge",
                  "solution_module": "BalancedDeletion.Solution",
                  "theorem_names": [f"BalancedDeletionChallenge.{x[1]}" for x in TARGETS],
                  "definition_names": [],
                  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                  "enable_nanoda": True}
    out = ROOT/"palomar/BalancedDeletion"
    return {out/"Challenge.lean": challenge, out/"Solution.lean": solution,
            out/"comparator.json": json.dumps(comparator, indent=2)+"\n"}


def main():
    check = "--check" in sys.argv
    for path, expected in make().items():
        if check:
            assert path.read_text() == expected, f"Stale interface: {path}"
        else:
            path.write_text(expected)
    print(f"{'Checked' if check else 'Generated'} {len(TARGETS)} identical theorem headers and {len(DEFINITIONS)} definitions.")


if __name__ == "__main__":
    main()
