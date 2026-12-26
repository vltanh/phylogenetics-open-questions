#!/usr/bin/env python3
"""Regenerate the separately compiled Challenge and Solution from exact headers."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / "palomar" / "SprtaAugmentation"
HEADERS = [
    ("interaction_criterion", """theorem interaction_criterion {V : Type*} {E : Type*}
    (base : V → V → Prop) (chosen : E → Prop) (tail head : E → V)
    (hb : Acyclic base) :
    Acyclic (Augmented base chosen tail head) ↔
      Acyclic (Interaction base chosen tail head)""",
     "exact SprtaAugmentation.interaction_criterion base chosen tail head hb"),
    ("port_reduction", """theorem port_reduction {I : Type*} {m : ℕ}
    (source target : Fin m → I) (chosen : Fin m → Prop) :
    Acyclic (Augmented (Chain (2 * m)) chosen (portTail source) (portHead target)) ↔
      Acyclic (Proposal chosen source target)""",
     "exact SprtaAugmentation.port_reduction source target chosen"),
    ("weighted_threshold_reduction", """theorem weighted_threshold_reduction {I : Type*} {m : ℕ}
    (source target : Fin m → I) (available : Finset (Fin m))
    (w : Fin m → ℚ) (threshold : ℚ) :
    (∃ F : Finset (Fin m), F ⊆ available ∧
      Acyclic (Augmented (Chain (2 * m)) (fun e => e ∈ F)
        (portTail source) (portHead target)) ∧ threshold ≤ retainedWeight w F) ↔
    (∃ F : Finset (Fin m), F ⊆ available ∧
      Acyclic (Proposal (fun e => e ∈ F) source target) ∧
        threshold ≤ retainedWeight w F)""",
     "exact SprtaAugmentation.weighted_threshold_reduction source target available w threshold"),
    ("free_pendant_ports_acyclic", """theorem free_pendant_ports_acyclic {I : Type*} {m : ℕ}
    (source target : Fin m → I) (chosen : Fin m → Prop) :
    Acyclic (Augmented (Chain (2 * m)) chosen (portHead source) (portTail target))""",
     "exact SprtaAugmentation.free_pendant_ports_acyclic source target chosen"),
]


def write():
    PALOMAR.mkdir(parents=True, exist_ok=True)
    defs = (ROOT / "SprtaAugmentation" / "Defs.lean").read_text()
    prelude = "\nnamespace SprtaAugmentationChallenge\n\nopen SprtaAugmentation\n\n"
    end = "end SprtaAugmentationChallenge\n"
    challenge = defs + prelude + "\n\n".join(header + " := by\n  sorry" for _, header, _ in HEADERS) + "\n\n" + end
    solution = "import SprtaAugmentation.Main\n" + prelude + "\n\n".join(
        header + " := by\n  " + proof for _, header, proof in HEADERS) + "\n\n" + end
    (PALOMAR / "Challenge.lean").write_text(challenge)
    (PALOMAR / "Solution.lean").write_text(solution)
    comparator = {
        "challenge_module": "SprtaAugmentation.Challenge",
        "solution_module": "SprtaAugmentation.Solution",
        "theorem_names": ["SprtaAugmentationChallenge." + name for name, _, _ in HEADERS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    (PALOMAR / "comparator.json").write_text(json.dumps(comparator, indent=2) + "\n")


if __name__ == "__main__":
    write()
