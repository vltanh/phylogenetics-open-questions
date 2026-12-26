module
public meta import Lean.Elab.Command
import all KilledSplit.Defs
import all KilledSplit.Survival
import all KilledSplit.Solution

open Lean Elab Command

elab "#auditLibrary" : command => do
  let env ← getEnv
  let included : List Name := [
    `KilledSplit.Defs,
    `KilledSplit.Survival,
    `KilledSplit.Solution]
  let required : List Name := [
    `KilledSplitChallenge.constant_success,
    `KilledSplitChallenge.rotation_criterion,
    `KilledSplitChallenge.rate_ratio,
    `KilledSplitChallenge.comb_exception,
    `KilledSplitChallenge.quartet_formula,
    `KilledSplitChallenge.split_intensities,
    `KilledSplitChallenge.quartet_decreases]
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
