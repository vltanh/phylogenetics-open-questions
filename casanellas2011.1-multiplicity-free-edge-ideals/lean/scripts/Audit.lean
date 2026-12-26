module

public meta import Lean.Elab.Command
import all CompatibleEdges.Defs
import all CompatibleEdges.Rows
import all CompatibleEdges.Moves
import all CompatibleEdges.Connectivity
import all CompatibleEdges.Flows
import all CompatibleEdges.Main
import all CompatibleEdges.Solution

/-!
# Deferred axiom audit

After building, run: lake env lean scripts/Audit.lean
This file has not been run. Its presence is not an axiom-audit result.
It checks the six original proof modules, the independent Solution, and all
eight selected elementary targets. The paper's representation-theoretic and
commutative-algebra applications are not formalized by these targets.
The imports use import all so theorem proof values are visible to the audit.
-/

open Lean Elab Command

namespace CompatibleEdgesAudit

meta def targets : List (String × Name × Name) :=
  [("Lemma 2.1", ``CompatibleEdges.sameRows_iff_counts, ``CompatibleEdgesChallenge.sameRows_iff_counts),
   ("Theorem 2.2", ``CompatibleEdges.flow_leaf_correspondence, ``CompatibleEdgesChallenge.flow_leaf_correspondence),
   ("Corollary 2.3", ``CompatibleEdges.flow_root_sum, ``CompatibleEdgesChallenge.flow_root_sum),
   ("Corollary 2.3", ``CompatibleEdges.zero_root_iff_total, ``CompatibleEdgesChallenge.zero_root_iff_total),
   ("Lemma 3.1", ``CompatibleEdges.colored_factorization_card, ``CompatibleEdgesChallenge.colored_factorization_card),
   ("Lemma 3.2", ``CompatibleEdges.exchange_sound, ``CompatibleEdgesChallenge.exchange_sound),
   ("Theorem 3.3", ``CompatibleEdges.tree_margin_iff_certificate, ``CompatibleEdgesChallenge.tree_margin_iff_certificate),
   ("Corollary 3.4", ``CompatibleEdges.flow_fiber_certificate, ``CompatibleEdgesChallenge.flow_fiber_certificate)]

meta def permittedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut out : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`CompatibleEdges).isPrefixOf m && m != `CompatibleEdges.Challenge then
      for c in d.constNames do
        out := out.insert c
  return out

elab "#auditCompatibleEdges" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for (label, original, solution) in targets do
    for n in [original, solution] do
      let axioms ← liftCoreM <| collectAxioms n
      logInfo m!"{label}: {n}; axioms: {axioms}"
      if axioms.any (!permittedAxioms.contains ·) then
        bad := bad.push n
  let library := libraryConstants env
  for n in library do
    let axioms ← liftCoreM <| collectAxioms n
    if axioms.any (!permittedAxioms.contains ·) then
      bad := bad.push n
  unless bad.isEmpty do
    throwError m!"Non-permitted axioms in: {bad}"
  logInfo m!"Checked {library.size} declarations; only permitted axioms found."

end CompatibleEdgesAudit

#auditCompatibleEdges
