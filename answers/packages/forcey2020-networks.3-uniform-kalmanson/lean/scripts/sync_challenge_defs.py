#!/usr/bin/env python3
"""Synchronize independent Challenge definitions and exact theorem statements.

The Challenge imports Mathlib only. The Solution imports the implementation.
Run with --check to inspect synchronization without changing files.
This is a textual audit; it does not compile or invoke Lean.
"""
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
BEGIN = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"
SPECS = [
    ("Graph", "extend_connected_pair", "hG hA₀ hB₀ hdis₀"),
    ("Graph", "linkage_iff_crossingForest", "hG a b c d"),
    ("Forest", "resistance_slack", "w a b c d"),
    ("Forest", "resistance_slack_second", "w a b c d"),
    ("Forest", "fixed_weight_criterion", "hG hw a b c d"),
    ("Forest", "twoForests_card_le", "G"),
    ("Main", "crossing_forest_witness", "hG hF hp"),
    ("Main", "uniform_quartet_iff", "hG a b c d"),
    ("Main", "uniform_order_iff", "hG t"),
    ("Main", "finite_test_family", "hG t"),
    ("Main", "pendant_invariance", "D r a b c d"),
]


def build():
    definitions = (ROOT / "ResistanceKalmanson/Defs.lean").read_text()
    shared = definitions[definitions.index(BEGIN): definitions.index(END) + len(END)]
    common = ("noncomputable section\nopen Finset SimpleGraph\n"
              "open scoped BigOperators\n")
    namespace = ("\nnamespace ResistanceKalmansonChallenge\n"
                 "open ResistanceKalmanson\n"
                 "variable {V : Type*} [Fintype V] [DecidableEq V]\n"
                 "attribute [local instance] Classical.propDecidable\n\n")
    challenge = ("module\n\npublic import Mathlib\n\n@[expose] public section\n\n"
                 "/-! Independent statement file. Intentional proof holes occur only here. -/\n"
                 + common + "\n" + shared + namespace)
    solution = ("module\n\npublic import ResistanceKalmanson.Main\n\n@[expose] public section\n\n"
                "/-! The Challenge's declarations, with exactly matching types. -/\n"
                + common + namespace)
    for module, name, arguments in SPECS:
        source = (ROOT / f"ResistanceKalmanson/{module}.lean").read_text()
        pattern = rf"(?ms)^(?:theorem|lemma) {re.escape(name)}\b.*? :=(?= by\n|\n)"
        found = re.search(pattern, source)
        if found is None:
            raise RuntimeError(f"Missing declaration: {module}.{name}")
        header = found.group().removesuffix(":=").rstrip()
        header = re.sub(r"^lemma ", "theorem ", header)
        challenge += header + " := by\n  sorry\n\n"
        solution += header + f" := by\n  exact ResistanceKalmanson.{name} {arguments}\n\n"
    challenge += "end ResistanceKalmansonChallenge\n"
    solution += "end ResistanceKalmansonChallenge\n"
    comparator = {
        "challenge_module": "ResistanceKalmanson.Challenge",
        "solution_module": "ResistanceKalmanson.Solution",
        "theorem_names": [f"ResistanceKalmansonChallenge.{name}" for _, name, _ in SPECS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = """module

public meta import Lean.Elab.Command
import all ResistanceKalmanson.Defs
import all ResistanceKalmanson.Graph
import all ResistanceKalmanson.Forest
import all ResistanceKalmanson.Main
import all ResistanceKalmanson.Solution

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`ResistanceKalmanson).isPrefixOf m && m != `ResistanceKalmanson.Challenge then
      for c in d.constNames do
        for ax in (← liftCoreM <| Lean.collectAxioms c) do
          unless ax ∈ allowed do throwError m!"{c} depends on {ax}"
        checked := checked + 1
  unless checked > 0 do throwError "No package declarations found"
  logInfo m!"Audited {checked} declarations in the library and its Solution."
"""
    return {ROOT / "palomar/ResistanceKalmanson/Challenge.lean": challenge,
            ROOT / "palomar/ResistanceKalmanson/Solution.lean": solution,
            ROOT / "palomar/ResistanceKalmanson/comparator.json": json.dumps(comparator, indent=2) + "\n",
            ROOT / "scripts/Audit.lean": audit}


if __name__ == "__main__":
    check = "--check" in sys.argv
    for path, expected in build().items():
        if check:
            if not path.exists() or path.read_text() != expected:
                raise SystemExit(f"Out of sync: {path.relative_to(ROOT)}")
        else:
            path.write_text(expected)
    print("PASS: the shared definitions and theorem statements match exactly.")
