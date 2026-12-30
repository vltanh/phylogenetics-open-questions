#!/usr/bin/env python3
"""Rebuild independent Palomar declarations from the reviewed source headers.

The challenge copies definitions only.  Its intentional theorem placeholders are
replaced in Solution by applications of the corresponding library proofs.
"""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    "foreign_balanced", "paired_balanced", "plain_balanced", "run_product", "run_expansion",
    "coordinate_suffix_cons", "offset_target_coordinate", "offset_sequence_sum",
    "pattern_program_law", "foreign_prefix_event", "paired_prefix_event",
    "word_survival_exit", "stopping_pattern_partition", "survival_difference",
    "expected_survival_difference", "group_candidate_rates", "prefix_mass_formula",
    "normalizer_pos", "expected_exit_factor", "observation_transform", "transform_is_moment",
    "finite_mixture_identifiability", "survival_mixture_identifiability", "filtered_endpoints",
    "endpoint_recovery", "dispersion_identity", "dispersion_zero_iff", "moment_logconvex",
    "ratio_increasing", "single_rate_recovery", "single_amplitude_recovery", "ratio_error_bound",
    "raw_mass_nonneg", "raw_mass_total", "actual_mask_distribution", "actual_count_distribution",
    "actual_exit_indicator", "actual_expected_exit", "raw_offset_rows", "raw_paired_rows",
    "actual_offset_mismatches", "actual_paired_mismatches", "offset_word_exit", "paired_word_exit",
    "averaged_actual_exit", "actual_candidates_exit", "actual_candidates_transform",
    "erased_word_eq_iff", "projection_multiplicity", "projection_statistics", "projection_last", "triangular_profile_recovery", "survival_histogram_sum", "counted_survival_correct", "bucket_dot_correct", "projection_buckets", "word_mismatch_coordinates", "counted_survival_matches", "counted_expected_survival", "counted_transform_matches",
]


def header(source: str, name: str) -> str:
    match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b", source)
    if not match:
        raise ValueError(name)
    end = source.index(":= by", match.start())
    return source[match.start():end].rstrip()


def explicit_arguments(signature: str, name: str) -> list[str]:
    text = signature[len("theorem " + name):]
    names, pos = [], 0
    closing = {"(": ")", "{": "}", "[": "]"}
    while pos < len(text):
        if text[pos].isspace():
            pos += 1
            continue
        if text[pos] == ":":
            return names
        opener = text[pos]
        if opener not in closing:
            raise ValueError((name, text[pos:pos + 40]))
        start, stack = pos + 1, [closing[opener]]
        pos += 1
        while stack:
            character = text[pos]
            if character in closing:
                stack.append(closing[character])
            elif character == stack[-1]:
                stack.pop()
            pos += 1
        if opener == "(":
            names.extend(text[start:pos - 1].split(":", 1)[0].split())
    raise ValueError(name)


def main():
    definitions = (ROOT / "MismatchSurvival/Defs.lean").read_text()
    shared = definitions.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split(
        "-- END SHARED DEFINITIONS", 1)[0]
    assembly = (ROOT / "MismatchSurvival/Assembly.lean").read_text()
    assembly_definitions = assembly.split("-- BEGIN ASSEMBLY DEFINITIONS\n", 1)[1].split(
        "-- END ASSEMBLY DEFINITIONS", 1)[0]
    counting = (ROOT / "MismatchSurvival/Counting.lean").read_text()
    counting_definitions = counting.split("-- BEGIN COUNTING DEFINITIONS\n", 1)[1].split(
        "-- END COUNTING DEFINITIONS", 1)[0]
    source = (ROOT / "MismatchSurvival/Main.lean").read_text() + "\n" + assembly + "\n" + counting
    challenge = ("module\n\npublic import Mathlib\n\n@[expose] public section\n\n"
                 "open scoped BigOperators\n\n-- BEGIN SHARED DEFINITIONS\n" + shared +
                 "-- END SHARED DEFINITIONS\n\nnamespace MismatchSurvival\n\n"
                 "-- BEGIN ASSEMBLY DEFINITIONS\n" + assembly_definitions +
                 "-- END ASSEMBLY DEFINITIONS\n\n"
                 "-- BEGIN COUNTING DEFINITIONS\n" + counting_definitions +
                 "-- END COUNTING DEFINITIONS\n\nend MismatchSurvival\n\n"
                 "namespace MismatchSurvivalChallenge\n\n"
                 "open MismatchSurvival\n\n")
    solution = ("module\n\npublic import MismatchSurvival.Counting\n\n@[expose] public section\n\n"
                "open scoped BigOperators\n\nnamespace MismatchSurvivalChallenge\n\n"
                "open MismatchSurvival\n\n")
    for name in TARGETS:
        declaration = header(source, name)
        args = " ".join(explicit_arguments(declaration, name))
        challenge += declaration + " := by\n  sorry\n\n"
        solution += declaration + " := by\n  exact MismatchSurvival." + name + " " + args + "\n\n"
    challenge += "end MismatchSurvivalChallenge\n"
    solution += "end MismatchSurvivalChallenge\n"
    out = ROOT / "palomar/MismatchSurvival"
    (out / "Challenge.lean").write_text(challenge)
    (out / "Solution.lean").write_text(solution)
    comparator = {"challenge_module": "MismatchSurvival.Challenge",
                  "solution_module": "MismatchSurvival.Solution",
                  "theorem_names": ["MismatchSurvivalChallenge." + n for n in TARGETS],
                  "definition_names": [],
                  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                  "enable_nanoda": True}
    (out / "comparator.json").write_text(json.dumps(comparator, indent=2) + "\n")
    (ROOT / "scripts/Audit.lean").write_text(
        "import MismatchSurvival.Solution\n\n" +
        "\n".join("#print axioms MismatchSurvivalChallenge." + n for n in TARGETS) + "\n")
    print(f"Generated {len(TARGETS)} independent challenge/solution targets.")


if __name__ == "__main__":
    main()
