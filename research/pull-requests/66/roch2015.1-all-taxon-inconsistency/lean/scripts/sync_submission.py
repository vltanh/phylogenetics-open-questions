#!/usr/bin/env python3
"""Regenerate the independent challenge and exact-signature solution wrappers.

Run with --check for a read-only reproducibility check. This is a source operation;
it does not elaborate Lean or run Comparator.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parent.parent
PACKAGE = ROOT.parent
DEST = ROOT / "palomar/ConcatenationNNI"
TARGETS = [
    ("Fitch", "stats_eq_enumeration", "Lemma 2.1"),
    ("Fitch", "stats_mass", "Lemma 2.1"),
    ("Fitch", "bernoulli_mass", "Lemma 2.1"),
    ("Fitch", "nni_stats_identity", "Lemma 2.2"),
    ("Fitch", "nni_enumeration_identity", "Lemma 2.2"),
    ("Fitch", "profile_matches_stats", "Section 3 definitions"),
    ("Fitch", "bernoulli_gap_factorization", "Theorem 3.1"),
    ("Bias", "bernoulli_gap_positive", "Theorem 3.1"),
    ("Bias", "bernoulli_gap_half", "Theorem 3.1"),
    ("Bias", "profile_nonneg", "Lemma 3.2"),
    ("Bias", "profile_singletons_pos", "Lemma 3.2"),
    ("Bias", "profile_order", "Lemma 3.2"),
    ("Bias", "profile_order_strict", "Lemma 3.2"),
    ("Bias", "profile_swap", "Lemma 3.2"),
    ("Bias", "gapDensity_nonneg", "Theorem 4.1"),
    ("Bias", "firstOrderGap_as_expectation", "Theorem 4.1"),
    ("Bias", "firstOrderGap_pos", "Theorem 4.1"),
    ("Bias", "firstOrderGap_pos_iff", "Theorem 4.1"),
    ("Bias", "all_taxon_certificate", "Corollary 4.2"),
    ("Quantitative", "profile_normalized", "Lemma 4.3"),
    ("Quantitative", "profile_excess_nonneg", "Lemma 4.3"),
    ("Quantitative", "profile_difference_lower", "Lemma 4.3"),
    ("Quantitative", "gapDensity_uniform_lower", "Theorem 4.4(a)"),
    ("Quantitative", "baseline_integral", "Theorem 4.4 proof"),
    ("Quantitative", "firstOrderGap_ge_one_sixtieth", "Theorem 4.4(b)"),
    ("Quantitative", "cherries_firstOrderGap", "Theorem 4.4(b), sharpness"),
    ("Main", "all_taxon_uniform_certificate", "Theorem 4.4(c)"),
    ("Transfer", "same_trial_separation", "Lemma 5.1"),
    ("Transfer", "likelihood_gap_lower_bound", "Theorem 5.2"),
    ("Transfer", "strict_likelihood_from_bounds", "Theorem 5.2, strict form"),
]


def shared(text):
    begin, end = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS\n"
    assert text.count(begin) == text.count(end) == 1
    return text[text.index(begin):text.index(end) + len(end)]


def signature(module, name):
    text = (ROOT / "ConcatenationNNI" / (module + ".lean")).read_text()
    match = re.search(r"(?m)^theorem " + name + r"\b([\s\S]*?) := by", text)
    assert match, name
    return "theorem " + name + match.group(1)


def arguments(sig, name):
    """Read all explicit and implicit top-level binders; invoke the theorem with @."""
    tail = sig[len("theorem " + name):].lstrip()
    result = []
    while tail.startswith(("(", "{")):
        stack, end = [], None
        for i, char in enumerate(tail):
            if char in "({[":
                stack.append(char)
            elif char in ")}]":
                stack.pop()
                if not stack:
                    end = i
                    break
        assert end is not None, name
        binder = tail[1:end]
        names, _ = binder.split(":", 1)
        result.extend(names.split())
        tail = tail[end + 1:].lstrip()
    assert tail.startswith(":"), (name, tail)
    return result


def outputs():
    defs = shared((ROOT / "ConcatenationNNI/Defs.lean").read_text())
    challenge = ("module\n\npublic import Mathlib\n\n"
                 "/-! Independent Palomar challenge. The only intended proof holes in this\n"
                 "package occur below. No project proof module is imported. -/\n\n"
                 "@[expose] public section\n\nnoncomputable section\n\n" + defs +
                 "\nnamespace ConcatenationNNIChallenge\nopen ConcatenationNNI\n\n")
    solution = ("module\n\npublic import ConcatenationNNI.Main\n\n"
                "/-! Exact-statement solution wrappers. Source reviewed; uncompiled. -/\n\n"
                "@[expose] public section\n\nnoncomputable section\n"
                "namespace ConcatenationNNIChallenge\nopen ConcatenationNNI\n\n")
    mapping = []
    for module, name, paper in TARGETS:
        sig = signature(module, name)
        args = arguments(sig, name)
        challenge += f"/-- {paper}. -/\n{sig} := by\n  sorry\n\n"
        solution += (f"/-- {paper}. -/\n{sig} := by\n"
                     f"  exact @ConcatenationNNI.{name}" +
                     (" " + " ".join(args) if args else "") + "\n\n")
        mapping.append(dict(paper=paper, target="ConcatenationNNIChallenge." + name,
                            library="ConcatenationNNI." + name,
                            source="lean/ConcatenationNNI/" + module + ".lean",
                            status="source-reviewed-uncompiled"))
    challenge += "end ConcatenationNNIChallenge\n"
    solution += "end ConcatenationNNIChallenge\n"
    config = dict(challenge_module="ConcatenationNNI.Challenge",
                  solution_module="ConcatenationNNI.Solution",
                  theorem_names=[x["target"] for x in mapping], definition_names=[],
                  permitted_axioms=["propext", "Quot.sound", "Classical.choice"],
                  enable_nanoda=True)
    return {DEST / "Challenge.lean": challenge,
            DEST / "Solution.lean": solution,
            DEST / "comparator.json": json.dumps(config, indent=2) + "\n",
            PACKAGE / "theorem-map.json": json.dumps(mapping, indent=2) + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, text in outputs().items():
        if args.check:
            assert path.read_text() == text, f"Regenerate {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    print(f"PASS: {len(TARGETS)} exact-signature targets; independent shared definitions")


if __name__ == "__main__":
    main()
