#!/usr/bin/env python3
"""Generate/check independent Palomar statements and exact source wrappers.

This is a source consistency check, not Lean elaboration or kernel checking.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Fitch", "unrooted_optimal", "t", "Lemma 1: unrestricted internal-edge optimum"),
    ("Fitch", "stem_optimal", "zero t", "Lemma 1: fixed-stem extension optimum"),
    ("Fitch", "join_score_assoc", "s t u", "Lemma 1: root-invariant score identity"),
    ("Scan", "allScores_correct", "zero l r", "Theorem 2: cached traversal correctness"),
    ("Scan", "allRootings_score", "l r w hw", "Lemma 1: root invariance"),
    ("Scan", "allRootings_length", "l r", "Theorem 2: all 2n-3 root edges"),
    ("Scan", "totalWork_count", "l r", "Theorem 2: 5n-8 summary merges"),
    ("RootMinimum", "individual_root_minimum", "zero l r", "Theorem 3: exact individual-root minimum"),
    ("RootMinimum", "stem_pairLower_decomposition", "zero t", "Theorem 3: residual binary penalty"),
    ("Transport", "matrix_scan_correct", "zero character l r i j", "Theorem 2: taxon-indexed cost matrices"),
    ("Transport", "root_matrix_decomposition", "zero character l r t ht", "Theorem 3: root cost matrix decomposition"),
    ("Transport", "certificate_optimal", "supply demand c x u v h", "Theorem 4: exact transportation certificate"),
    ("Transport", "all_root_certificate", "zero character l r supply demand flow u v cert", "Theorem 4: global all-root optimum"),
    ("Transport", "concrete_optimum_bounds", "zero character l r t ht supply demand x y hx hy", "Theorem 5: exact-baseline interval"),
    ("Transport", "concrete_root_sensitivity", "zero character l r t w ht hw supply demand x y hx hy", "Theorem 5: full-mass root sensitivity"),
    ("Transport", "concrete_common_root_iff", "zero character l r t ht supply demand x y hx hy", "Theorem 5: common-root equality characterization"),
    ("RootMinimum", "common_root_obstruction", "", "Proposition 6: quartet common-root obstruction"),
    ("RootMinimum", "sharp_sensitivity", "mass", "Proposition 6: sharpness at arbitrary mass"),
    ("RootMinimum", "constant_zero_cost", "zero t", "Theorem 5: zero-cost destination slack"),
    ("Transport", "optimal_root_sensitivity_weighted", "supply demand base p q x y cap hp hx hy", "Theorem 5: sensitivity with unused target capacity"),
    ("Transport", "optimum_weighted_bounds", "supply demand base penalty x y cap hp hx hy", "Theorem 5: baseline interval with unused target capacity"),
    ("Transport", "one_source_objective", "supply demand cost x hx", "Proposition 6: forced flow for one source type"),
]


def signature(module, name):
    text = (ROOT / "AllRootMisfits" / (module + ".lean")).read_text()
    start = text.index("theorem " + name + " ")
    tail = text[start:]
    stop = re.search(r":=\s*(?:by\b|⟨)", tail)
    if stop is None:
        raise ValueError(f"No proof boundary for {name}")
    return tail[:stop.start()].rstrip()


def contents():
    defs = (ROOT / "AllRootMisfits/Defs.lean").read_text()
    begin, end = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS\n"
    shared = defs[defs.index(begin):defs.index(end) + len(end)]
    context = """namespace AllRootMisfitsChallenge
open AllRootMisfits
open scoped BigOperators
local notation "Tree" => AllRootMisfits.Tree
variable {α : Type*} [DecidableEq α]
variable {I J : Type*} [Fintype I] [Fintype J]

"""
    challenge = "module\n\npublic import Mathlib.Tactic\n\n@[expose] public section\n\n" + shared + "\n" + context
    solution = "module\n\npublic import AllRootMisfits.Main\n\n@[expose] public section\n\n" + context
    alignment = []
    for module, name, arguments, paper in TARGETS:
        head = signature(module, name)
        challenge += f"/-- {paper}. Deliberate independent challenge hole. -/\n{head} := by\n  sorry\n\n"
        solution += f"/-- {paper}. Verified proof wrapper. -/\n{head} := by\n  exact AllRootMisfits.{name}{' ' + arguments if arguments else ''}\n\n"
        alignment.append({"source": paper, "lean": "AllRootMisfitsChallenge." + name,
                          "module": "AllRootMisfits.Solution", "status": "proved",
                          "library": f"AllRootMisfits/{module}.lean"})
    challenge += "end AllRootMisfitsChallenge\n"
    solution += "end AllRootMisfitsChallenge\n"
    comparator = {"challenge_module": "AllRootMisfits.Challenge",
                  "solution_module": "AllRootMisfits.Solution",
                  "theorem_names": ["AllRootMisfitsChallenge." + x[1] for x in TARGETS],
                  "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                  "enable_nanoda": True}
    audit = "module\n\npublic import AllRootMisfits.Solution\n\n" + "\n".join(
        "#print axioms AllRootMisfitsChallenge." + x[1] for x in TARGETS) + "\n"
    return {ROOT / "palomar/AllRootMisfits/Challenge.lean": challenge,
            ROOT / "palomar/AllRootMisfits/Solution.lean": solution,
            ROOT / "palomar/AllRootMisfits/comparator.json": json.dumps(comparator, indent=2) + "\n",
            ROOT / "palomar/AllRootMisfits/alignment.json": json.dumps(alignment, indent=2) + "\n",
            ROOT / "scripts/Audit.lean": audit}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, text in contents().items():
        if args.check:
            assert path.read_text() == text, f"Out of sync: {path}"
        else:
            path.write_text(text)
    for path in ROOT.rglob("*.lean"):
        if ".lake" in path.parts:
            continue
        source = path.read_text()
        assert source.splitlines()[0] == "module", f"Missing module header: {path}"
        assert len(source.splitlines()) <= 10000
        if path.name != "Challenge.lean":
            assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", source), f"Admission or axiom in {path}"
    challenge = ROOT / "palomar/AllRootMisfits/Challenge.lean"
    assert len(challenge.read_text().splitlines()) <= 1000 and challenge.stat().st_size <= 100 * 1024
    print(f"{len(TARGETS)} exact target headers, independent definitions, module headers and admission guards pass. This check is static.")


if __name__ == "__main__":
    main()
