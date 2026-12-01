#!/usr/bin/env python3
"""Synchronize independent Palomar definitions and exact target statements.

Run without arguments to rewrite Challenge/Solution/Audit/configuration;
--check validates byte-for-byte correspondence without invoking Lean.
"""
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    "literal_breaks_eq": "C hC S",
    "regular_handshake": "A hA d hd",
    "circle_card": "C hC",
    "doubleton_breaks": "C hC S hS",
    "shuffle_winners": "C hC S hS",
    "exact_score": "hn C hC S hS",
    "adjacency_score_range": "hn",
    "four_fifths_cutoff": "hn",
    "retention_iff": "hn C hC S hS τ hτ hcut",
    "strict_retention_iff": "hn C hC S hS τ hτ hcut",
    "retained_eq_inter": "hn C A hC hA τ hτ hcut",
    "retained_bound": "hn C A hC hA τ hτ hcut",
    "retains_n_iff": "hn C A hC hA τ hτ hcut",
    "hamiltonian_reduction": "hn A hA τ hτ hcut",
    "row_ones_eq_degree": "A a",
    "cubic_encoding": "A hA hd",
    "tsp_identity": "hn C A hC hA τ hτ hcut",
    "same_optimum_orders": "hn C D A hC hD hA τ hτ hcut",
    "weighted_tsp_identity": "hn C hC P hP w τ hτ hcut",
    "score_tsp_identity": "hn C hC P hP w",
}


def generated():
    defs = (ROOT / "NoisyOrder/Defs.lean").read_text()
    begin = defs.index("-- BEGIN SHARED DEFINITIONS")
    end = defs.index("-- END SHARED DEFINITIONS") + len("-- END SHARED DEFINITIONS")
    shared = defs[begin:end] + "\n"
    main = (ROOT / "NoisyOrder/Main.lean").read_text()
    declarations = dict(re.findall(r"^theorem (\w+)([\s\S]*?) := by\n", main, re.M))
    # `declarations` retains only the headers; no project proof enters Challenge.
    preamble = ("\nnamespace NoisyOrderChallenge\n\nopen Finset NoisyOrder\n\n"
                "variable {α : Type*} [Fintype α] [DecidableEq α]\n"
                "variable {J : Type*} [Fintype J]\n\n")
    challenge = "module\n\npublic import Mathlib\n\n@[expose] public section\n\n" + shared + preamble
    solution = "module\n\npublic import NoisyOrder.Main\n\n@[expose] public section\n" + preamble
    for name, args in TARGETS.items():
        header = "theorem " + name + declarations[name]
        challenge += header + " := by\n  sorry\n\n"
        solution += header + f" := by\n  exact NoisyOrder.{name} {args}\n\n"
    challenge += "end NoisyOrderChallenge\n"
    solution += "end NoisyOrderChallenge\n"
    audit = """module

public meta import Lean.Elab.Command
import all NoisyOrder.Defs
import all NoisyOrder.Main
import all NoisyOrder.Solution

"""
    audit += "".join(f"#print axioms NoisyOrderChallenge.{name}\n" for name in TARGETS)
    audit += """
open Lean Elab Command

elab "#auditNoisyOrder" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`NoisyOrder).isPrefixOf moduleName && moduleName != `NoisyOrder.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditNoisyOrder
"""
    config = {
        "challenge_module": "NoisyOrder.Challenge",
        "solution_module": "NoisyOrder.Solution",
        "theorem_names": ["NoisyOrderChallenge." + n for n in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        "palomar/NoisyOrder/Challenge.lean": challenge,
        "palomar/NoisyOrder/Solution.lean": solution,
        "palomar/NoisyOrder/comparator.json": json.dumps(config, indent=2) + "\n",
        "scripts/Audit.lean": audit,
    }


def main():
    check = "--check" in sys.argv[1:]
    for path, expected in generated().items():
        target = ROOT / path
        if check:
            if not target.exists() or target.read_text() != expected:
                raise SystemExit(f"Mismatch: {path}")
        else:
            target.write_text(expected)
    print(f"{len(TARGETS)} independent target statements, shared definitions and wrappers "
          + ("match." if check else "synchronized."))


if __name__ == "__main__":
    main()
