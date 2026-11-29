module

public meta import Lean.Elab.Command
import all Rarefaction.Defs
import all Rarefaction.Main
import all Rarefaction.Mean
import all Rarefaction.Bias
import all Rarefaction.Depth
import all Rarefaction.BalanceOne
import all Rarefaction.Solution

/-! Enforcing audit of every library and Solution declaration. The Challenge is not
imported: its deliberate holes are target statements, never proof dependencies.
`import all` makes proof bodies visible to `Lean.collectAxioms` under Lean's module system.
Run after `lake build Rarefaction Palomar`: any nonstandard axiom is a hard error. -/

open Lean Elab Command

namespace RarefactionAudit

meta def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isProjectModule (m : Name) : Bool :=
  (`Rarefaction).isPrefixOf m && m != `Rarefaction.Challenge

meta def requiredResults : List Name :=
  [``Rarefaction.split_fiber_card,
   ``Rarefaction.sampleMean_count,
   ``Rarefaction.sampleMean_diversity,
   ``Rarefaction.expected_bwpd,
   ``Rarefaction.sampleMean_full,
   ``Rarefaction.balanceWeight_zero,
   ``Rarefaction.balanceWeight_symm,
   ``Rarefaction.exponent_robustness_counterexample,
   ``Rarefaction.sampleMean_average,
   ``Rarefaction.sampleMean_concave_le,
   ``Rarefaction.concave_balance_profile,
   ``Rarefaction.expected_balance_profile_le,
   ``Rarefaction.sampleMean_nested,
   ``Rarefaction.concave_depth_monotone,
   ``Rarefaction.balance_one_unbiased_iff,
   ``Rarefaction.expected_bwpd_one_unbiased_iff]

elab "#audit_rarefaction" : command => do
  let env ← getEnv
  let mut checked : NameSet := {}
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isProjectModule m then
      for c in d.constNames do
        let axioms ← liftCoreM <| collectAxioms c
        if axioms.any (!permitted.contains ·) then
          bad := bad.push c
          logError m!"{c} has forbidden axioms: {axioms}"
        checked := checked.insert c
  for n in requiredResults do
    unless checked.contains n do
      throwError m!"Required theorem was not audited: {n}"
    let axioms ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axioms}"
  if checked.size == 0 then
    throwError "No project declarations found; audit configuration is invalid."
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms detected in {bad}"
  logInfo m!"AUDIT PASS: {checked.size} library/Solution declarations use only propext, Classical.choice, Quot.sound."

#audit_rarefaction

end RarefactionAudit
