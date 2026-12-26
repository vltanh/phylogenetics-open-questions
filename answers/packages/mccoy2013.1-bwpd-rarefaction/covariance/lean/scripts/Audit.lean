import Lean.Elab.Command
import RarefactionCovariance.Moments
import RarefactionCovariance.Solution

/-! Enforcing audit of every library and Solution declaration. The Challenge is not
imported: its deliberate holes are target statements, never proof dependencies.
Ordinary imports expose proof bodies for this legacy-module library.
Run after `lake build Rarefaction Palomar`: any nonstandard axiom is a hard error. -/

open Lean Elab Command

namespace RarefactionCovarianceAudit

def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isProjectModule (m : Name) : Bool :=
  ((`Rarefaction).isPrefixOf m || (`RarefactionCovariance).isPrefixOf m) &&
    m != `RarefactionCovariance.Challenge

def requiredResults : List Name :=
  [``RarefactionCovariance.sum_split_fiber,
   ``RarefactionCovariance.sum_split_samples,
   ``RarefactionCovariance.sum_count,
   ``RarefactionCovariance.sampleMean_pair_disjoint,
   ``RarefactionCovariance.sampleMean_pair_nested,
   ``RarefactionCovariance.sampleMean_pair,
   ``RarefactionCovariance.expected_product,
   ``RarefactionCovariance.exact_covariance,
   ``RarefactionCovariance.exact_bwpd_variance,
   ``RarefactionCovariance.sampleVar_centered,
   ``RarefactionCovariance.rarefaction_chebyshev]

elab "#audit_covariance" : command => do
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

#audit_covariance

end RarefactionCovarianceAudit
