#!/usr/bin/env python3
"""Synchronize independent definitions, targets, and complete Solution proofs.

This is a source consistency check, not compilation or kernel verification.
Solution repeats the entire development because independent structures cannot
be transported by definitionally equal wrappers across namespaces.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["Closure", "Model", "Histories", "Moments", "MaxProduct", "Counterexample"]
TARGETS = [
    ("Closure", "iterate_word_sum"),
    ("Closure", "wordList_injective"),
    ("Closure", "wordList_surjective"),
    ("Histories", "traceBlocks_sum"),
    ("Histories", "traceBlocks_injective"),
    ("Histories", "raw_history_has_trace"),
    ("Histories", "rawWeight_trace"),
    ("Histories", "invalid_trace_weight_zero"),
    ("Model", "Model.kernel_contracts"),
    ("Model", "Model.history_series_summable"),
    ("Model", "Model.suffix_is_history_sum"),
    ("Closure", "close_equation"),
    ("Closure", "fixed_point_unique"),
    ("Closure", "resolvent_identity"),
    ("Closure", "resolvent_apply"),
    ("Model", "Model.suffix_recurrence"),
    ("Model", "Model.recurrence_unique"),
    ("Model", "Model.finite_matrix_recurrence"),
    ("Model", "Model.final_position"),
    ("Model", "Model.rho_one"),
    ("Moments", "countMoment_summable"),
    ("Moments", "Model.count_is_history_sum"),
    ("Moments", "Model.count_recurrence"),
    ("Moments", "Model.posterior_mean_path_formula"),
    ("MaxProduct", "simple_path_dominates"),
    ("MaxProduct", "max_closure_exact"),
    ("MaxProduct", "max_closure_matrix_apply"),
    ("MaxProduct", "finiteMaximum_mul_nonneg"),
    ("MaxProduct", "Model.map_recurrence"),
    ("MaxProduct", "Model.map_recurrence_unique"),
    ("MaxProduct", "Model.map_history_attained"),
    ("MaxProduct", "Model.raw_history_le_map"),
    ("Counterexample", "bridge_one_identity"),
    ("Counterexample", "bridge_two_identity"),
    ("Counterexample", "empty_bridge_beats_all_emptyfree"),
]


def body(module):
    text = (ROOT / f"MarkovGeoPIP/{module}.lean").read_text()
    return text.split("namespace MarkovGeoPIP\n", 1)[1].rsplit("end MarkovGeoPIP", 1)[0]


def outputs():
    definitions = body("Defs")
    prefix = ("import Mathlib\n\nnamespace MarkovGeoPIPChallenge\n\n"
              "-- BEGIN COPIED DEFINITIONS\n" + definitions + "-- END COPIED DEFINITIONS\n\n")
    challenge = prefix
    for module, name in TARGETS:
        pattern = rf"^theorem {re.escape(name)}\b[^\n]*(?:\n[ \t]+.*?)*?(?= := by)"
        match = re.search(pattern, body(module), re.MULTILINE)
        if not match:
            raise RuntimeError(f"Missing theorem {name}")
        challenge += match.group(0).rstrip() + " := by\n  sorry\n\n"
    challenge += "end MarkovGeoPIPChallenge\n"
    solution = prefix + "\n".join(body(module) for module in MODULES)
    solution += "\nend MarkovGeoPIPChallenge\n"
    comparator = {
        "challenge_module": "MarkovGeoPIP.Challenge",
        "solution_module": "MarkovGeoPIP.Solution",
        "theorem_names": ["MarkovGeoPIPChallenge." + name for _, name in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import MarkovGeoPIP.Main\n\n" + "\n".join(
        "#print axioms MarkovGeoPIP." + name for _, name in TARGETS) + "\n"
    folder = ROOT / "palomar/MarkovGeoPIP"
    return {folder / "Challenge.lean": challenge, folder / "Solution.lean": solution,
            folder / "comparator.json": json.dumps(comparator, indent=2) + "\n",
            ROOT / "scripts/Audit.lean": audit}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, content in outputs().items():
        if args.check:
            assert path.read_text() == content, f"Out of synchronization: {path}"
        else:
            path.write_text(content)
    paths = list((ROOT / "MarkovGeoPIP").glob("*.lean"))
    paths += [ROOT / "palomar/MarkovGeoPIP/Solution.lean"]
    for path in paths:
        text = re.sub(r"/\-[\s\S]*?\-/", "", path.read_text())
        text = re.sub(r"--[^\n]*", "", text)
        assert not re.search(r"\b(sorry|admit|axiom)\b", text), path
    print(f"Static synchronization passed: {len(TARGETS)} targets; complete copied Solution; no proof-development holes.")


if __name__ == "__main__":
    main()
