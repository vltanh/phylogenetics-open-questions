import Lean.Elab.Command
import Rarefaction.Defs
import Rarefaction.Main
import Rarefaction.Mean
import Rarefaction.Bias
import Rarefaction.Depth
import Rarefaction.BalanceOne
import Rarefaction.Covariance
import Rarefaction.Tail
import Rarefaction.Solution

/-! Enforcing audit of every library and Solution declaration. The Challenge is not
imported: its deliberate holes are target statements, never proof dependencies.
Ordinary imports expose proof bodies for this legacy-module library.
Run after `lake build Rarefaction Palomar`: any nonstandard axiom is a hard error. -/

open Lean Elab Command

namespace RarefactionAudit

def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isProjectModule (m : Name) : Bool :=
  (`Rarefaction).isPrefixOf m && m != `Rarefaction.Challenge

def requiredResults : List Name :=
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
   ``Rarefaction.expected_bwpd_one_unbiased_iff,
   ``Rarefaction.three_fiber_card,
   ``Rarefaction.sampleMean_three,
   ``Rarefaction.joint_disjoint,
   ``Rarefaction.joint_nested,
   ``Rarefaction.sampleMean_joint_laminar,
   ``Rarefaction.variance_sum,
   ``Rarefaction.variance_diversity,
   ``Rarefaction.balanceWeight_eq_balancePower,
   ``Rarefaction.balance_tail_transform,
   ``Rarefaction.triangle_card_le]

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
