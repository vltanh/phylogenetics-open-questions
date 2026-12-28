#!/usr/bin/env python3
"""Reproduce the independent specification and full proof-source replay.

The Solution imports only Mathlib and replays the reviewed proof sources in the
Challenge namespace. It therefore does not rely on a definitional identification
between independently declared inductive types.
"""
import argparse
import json
import re
from itertools import groupby
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1]
MODULES = ["Defs", "Synchronization", "Bounds", "Bellman", "Columns",
           "Compression", "Lattice", "StateCount", "Conversion", "WeightedBand",
           "RowConversion", "EndToEnd", "Threshold"]
TARGETS = [
    "synchronize_one", "synchronize_all", "synchronized_preserves_input",
    "hamming_eq_zero_iff", "compress_alignment", "pairCost_perm",
    "weighted_expansion", "interclass_sharp_lower", "interclass_linear_lower",
    "single_heavy_interMass", "class_bound", "compressed_alignment_class_bound",
    "nonconstant_column_lower", "alignment_prefix_band", "weighted_alignment_band",
    "row_column_identity", "rows_to_columns_cost", "chosen_rows_column_alignment",
    "columns_to_path", "path_to_columns", "banded_alignment_decision",
    "normalized_weighted_decision", "normalized_original_decision",
    "normalized_original_value", "banded_alignment_threshold",
    "normalized_original_threshold", "normalized_original_optimal_value",
    "original_class_count", "odd_class_bound_tight", "bellman_correct",
    "lattice_path_fuel", "state_count_as_card", "work_bound_from_classes",
    "inputBandCode_injective", "input_band_state_count",
]
DECL = re.compile(r"^(?:(?:noncomputable|private|protected)\s+)*(def|structure|inductive|theorem|lemma)\s+(\w+)", re.M)


def declarations(text):
    matches = list(DECL.finditer(text))
    for i, match in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else text.rfind("end NormalizedSP")
        body = text[match.start():end].rstrip()
        # A declaration owns its text through the proof, but not the next doc comment.
        trailing = body.rfind("\n/--")
        if trailing >= 0 and body[trailing:].count("/-") == body[trailing:].count("-/"):
            body = body[:trailing].rstrip()
        yield match.group(1), match.group(2), body


def render():
    definitions = []
    targets = {}
    variable_contexts = {}
    replay = ["import Mathlib\n\n/-! Generated full proof-source replay; run scripts/sync_submission.py. -/\n"]
    for module in MODULES:
        source = (LEAN / "NormalizedSP" / (module + ".lean")).read_text()
        replay.append("\n/- Source module: " + module + " -/\n")
        replay.append(re.sub(r"^import .*\n", "", source, flags=re.M)
                      .replace("namespace NormalizedSP", "namespace NormalizedSPChallenge")
                      .replace("end NormalizedSP", "end NormalizedSPChallenge"))
        variables = tuple(re.findall(r"^variable .*$", source, re.M))
        for kind, name, body in declarations(source):
            if kind in ("def", "structure", "inductive"):
                definitions.append(body)
            if name in TARGETS:
                assert ":= by" in body, name
                variable_contexts[name] = variables
                targets[name] = body.split(":= by", 1)[0].rstrip() + " := by\n  sorry\n"
    assert set(targets) == set(TARGETS), set(TARGETS) - set(targets)
    challenge = "import Mathlib\n\nnamespace NormalizedSPChallenge\n\n" + "\n\n".join(definitions)
    challenge += "\n\n"
    for variables, names in groupby(TARGETS, variable_contexts.__getitem__):
        # Preserve each theorem's source context, including universe parameter names.
        if variables:
            challenge += "section\n\n" + "\n".join(variables) + "\n\n"
        challenge += "\n".join(targets[name] for name in names) + "\n"
        if variables:
            challenge += "end\n\n"
    challenge += "end NormalizedSPChallenge\n"
    comparator = {"challenge_module": "NormalizedSP.Challenge",
                  "solution_module": "NormalizedSP.Solution",
                  "theorem_names": ["NormalizedSPChallenge." + name for name in TARGETS],
                  "definition_names": [],
                  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                  "enable_nanoda": True}
    audit = "import NormalizedSP.Main\n\n" + "\n".join("#print axioms NormalizedSP." + name for name in TARGETS) + "\n"
    return {LEAN / "palomar/NormalizedSP/Challenge.lean": challenge,
            LEAN / "palomar/NormalizedSP/Solution.lean": "".join(replay),
            LEAN / "palomar/NormalizedSP/comparator.json": json.dumps(comparator, indent=2) + "\n",
            LEAN / "scripts/Audit.lean": audit}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    outputs = render()
    for path, text in outputs.items():
        if args.check:
            assert path.read_text() == text, f"out-of-date generated file: {path}"
        else:
            path.write_text(text)
    print(f"{len(TARGETS)} targets; definitions and full proof replay synchronized")


if __name__ == "__main__":
    main()
