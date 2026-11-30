module

public meta import Lean.Elab.Command
import all PAMTraps.Defs
import all PAMTraps.Metric
import all PAMTraps.Main
import all PAMTraps.Solution

/-! Enforcing transitive dependency audit, adapted from the requested reference package.
Run after lake build. This source was prepared but has not been executed. -/

open Lean Elab Command

namespace Audit

meta def targets : List Name :=
  [``PAMTrapsChallenge.card_leaves,
   ``PAMTrapsChallenge.dist_nonneg,
   ``PAMTrapsChallenge.dist_eq_zero_iff,
   ``PAMTrapsChallenge.dist_symm,
   ``PAMTrapsChallenge.dist_triangle,
   ``PAMTrapsChallenge.nearest_isLeast,
   ``PAMTrapsChallenge.exchanges_bad,
   ``PAMTrapsChallenge.cost_profile,
   ``PAMTrapsChallenge.bad_cost,
   ``PAMTrapsChallenge.good_cost,
   ``PAMTrapsChallenge.all_proper_exchanges_worse,
   ``PAMTrapsChallenge.good_unique,
   ``PAMTrapsChallenge.escape_iff_good,
   ``PAMTrapsChallenge.improving_exchange_radius,
   ``PAMTrapsChallenge.perturbed_gap]

meta def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`PAMTraps).isPrefixOf m && m != `PAMTraps.Challenge

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut out : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        out := out.insert c
  return out

elab "#audit" : command => do
  let env ← getEnv
  let library := libraryConstants env
  let mut failures : Array Name := #[]
  for n in targets do
    let dependencies ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {dependencies}"
    if dependencies.any (!permitted.contains ·) then failures := failures.push n
  for n in library do
    let dependencies ← liftCoreM <| collectAxioms n
    if dependencies.any (!permitted.contains ·) then failures := failures.push n
  unless failures.isEmpty do
    throwError m!"Nonstandard dependencies in: {failures}"
  logInfo m!"Checked {library.size} library declarations and {targets.length} targets."

end Audit

#audit
