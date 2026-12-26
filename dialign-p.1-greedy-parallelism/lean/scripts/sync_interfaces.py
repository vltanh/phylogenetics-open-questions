#!/usr/bin/env python3
"""Generate independent Palomar statements; --check performs no writes or compilation."""
import argparse
import json
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1]
TARGET = LEAN / "palomar" / "GreedyAnchors"

# Header strings are shared verbatim between Challenge and Solution.
TARGETS = [
    ("length_one_feasible", "Theorem 1",
     "{α : Type*} (sequences : List (List α)) (F : Set (α × α))\n"
     "    (hshort : ∀ s, s ∈ sequences → s.length ≤ 1) : FamilyFeasible sequences F",
     "sequences F hshort"),
    ("sequence_short", "Lemma 2",
     "(s : SeqId G) : (sequence s).length ≤ 2", "s"),
    ("requested_crosses_sequences", "Lemma 2",
     "(S : Set V) (f : Fragment G) (hf : f ∈ closed S) : owner f.1 ≠ owner f.2",
     "S f hf"),
    ("reduction_sequence_count", "Lemma 2",
     "{n : ℕ} (H : Graph (Fin n)) :\n"
     "    (reductionSequences H).length = 2 * n + (incidenceList H).length", "H"),
    ("reduction_residue_count", "Lemma 2",
     "{n : ℕ} (H : Graph (Fin n)) :\n"
     "    ((reductionSequences H).map List.length).sum =\n"
     "      2 * n + 2 * (incidenceList H).length", "H"),
    ("reduction_input_length", "Lemma 2",
     "{n : ℕ} (H : Graph (Fin n)) :\n"
     "    (reductionInput H).length = 2 * (incidenceList H).length + n", "H"),
    ("anchorPrefix_spec", "Lemma 2",
     "[Fintype V] : listSet (anchorPrefix G) = Anchors G", "(G := G)"),
    ("feasible_iff_independent", "Theorem 3",
     "(S : Set V) : Feasible (closed (G := G) S) ↔ Independent G S", "S"),
    ("three_column_realization", "Theorem 3",
     "(S : Set V) (hS : Independent G S) :\n"
     "    ∃ c : Site G → ℕ, (∀ p, c p ≤ 2) ∧ OrderCorrect c ∧\n"
     "      ∀ f, f ∈ closed S → Satisfies c f", "S hS"),
    ("feasible_list_accepted", "Lemma 4",
     "(xs : List (Fragment G)) (F : Set (Fragment G))\n"
     "    (h : Feasible (F ∪ listSet xs)) :\n"
     "    fragmentScan xs F = F ∪ listSet xs", "xs F h"),
    ("full_scan_simulation", "Theorem 5",
     "(prefix : List (Fragment G)) (order : List V)\n"
     "    (hp : listSet prefix = Anchors G) :\n"
     "    fragmentScan (prefix ++ order.map (vertexFragment (G := G))) ∅ =\n"
     "      closed (independentScan G order ∅)", "prefix order hp"),
    ("canonical_target_equivalence", "Theorem 5, finite target",
     "{n : ℕ} (H : Graph (Fin n)) (target : Fin n) :\n"
     "    vertexFragment target ∈ fragmentScan (reductionInput H) ∅ ↔\n"
     "      target ∈ independentScan H (canonicalOrder n) ∅", "H target"),
    ("anchor_subset_three_columns", "Theorem 5, intermediate copying prefixes",
     "(F : Set (Fragment G)) (hF : F ⊆ Anchors G) :\n"
     "    ∃ c : Site G → ℕ, (∀ p, c p ≤ 2) ∧ OrderCorrect c ∧\n"
     "      ∀ f, f ∈ F → Satisfies c f", "F hF"),
    ("full_scan_three_columns", "Theorem 5, arbitrary candidate prefixes",
     "(prefix : List (Fragment G)) (order : List V)\n"
     "    (hp : listSet prefix = Anchors G) :\n"
     "    ∃ c : Site G → ℕ, (∀ p, c p ≤ 2) ∧ OrderCorrect c ∧\n"
     "      ∀ f, f ∈ fragmentScan (prefix ++ order.map vertexFragment) ∅ → Satisfies c f",
     "prefix order hp"),
]


def outputs():
    defs = (LEAN / "GreedyAnchors" / "Defs.lean").read_text()
    shared = defs[defs.index("namespace GreedyAnchors"):].rstrip() + "\n"
    prelude = ("namespace GreedyAnchorsChallenge\n\nopen GreedyAnchors\n\n"
               "universe u\nvariable {V : Type u} {G : Graph V}\n\n")
    challenge = ("import Mathlib\n\n"
                 "/- Independent statements. Intentional holes only; do not import in Solution. -/\n"
                 "-- BEGIN SHARED DEFINITIONS\n" + shared +
                 "-- END SHARED DEFINITIONS\n\n" + prelude)
    solution = "import GreedyAnchors.Main\n\n" + prelude
    for name, source, header, arguments in TARGETS:
        declaration = f"/-- {source}. Source-reviewed draft; uncompiled. -/\n" \
                      f"theorem {name} {header} := by\n"
        challenge += declaration + "  sorry\n\n"
        solution += declaration + f"  exact GreedyAnchors.{name} {arguments}\n\n"
    challenge += "end GreedyAnchorsChallenge\n"
    solution += "end GreedyAnchorsChallenge\n"
    config = dict(challenge_module="GreedyAnchors.Challenge",
                  solution_module="GreedyAnchors.Solution",
                  theorem_names=["GreedyAnchorsChallenge." + row[0] for row in TARGETS],
                  definition_names=[],
                  permitted_axioms=["propext", "Quot.sound", "Classical.choice"],
                  enable_nanoda=True)
    audit = "import GreedyAnchors.Solution\n\n" + "\n".join(
        f"#print axioms GreedyAnchorsChallenge.{row[0]}" for row in TARGETS) + "\n"
    return {TARGET / "Challenge.lean": challenge, TARGET / "Solution.lean": solution,
            TARGET / "comparator.json": json.dumps(config, indent=2) + "\n",
            LEAN / "scripts" / "Audit.lean": audit}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, expected in outputs().items():
        if args.check:
            assert path.read_text() == expected, f"stale generated interface: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    print(f"{'checked' if args.check else 'generated'} {len(TARGETS)} paired targets; no Lean execution")


if __name__ == "__main__":
    main()
