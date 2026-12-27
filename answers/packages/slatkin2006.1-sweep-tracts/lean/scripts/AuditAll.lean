import Lean.Elab.Command
import SweepTracts.Defs
import SweepTracts.Main
import SweepTracts.Solution

open Lean Elab Command

elab "#auditLibrary" : command => do
  let env ← getEnv
  let included : List Name := [
    `SweepTracts.Defs,
    `SweepTracts.Main,
    `SweepTracts.Solution]
  let required : List Name := [
    `SweepTractsChallenge.concordance_profile,
    `SweepTractsChallenge.overlay_covariance,
    `SweepTractsChallenge.integrated_concordance_gain,
    `SweepTractsChallenge.one_sided_mean_addition,
    `SweepTractsChallenge.exponential_core_transform,
    `SweepTractsChallenge.markov_capture_transform,
    `SweepTractsChallenge.concordant_conditional_gain]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  for name in required do
    unless env.contains name do
      throwError "Solution declaration missing"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for name in required do
    unless checked.contains name do
      throwError "Solution declaration bypassed the library axiom check"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#auditLibrary
