import Lean.Elab.Command
import GappedTails.Defs
import GappedTails.Main
import GappedTails.Solution

open Lean Elab Command

elab "#auditLibrary" : command => do
  let env ← getEnv
  let included : List Name := [
    `GappedTails.Defs,
    `GappedTails.Main,
    `GappedTails.Solution]
  let required : List Name := [
    `GappedTailsChallenge.lattice_language,
    `GappedTailsChallenge.binary_null_encoding,
    `GappedTailsChallenge.rounding_path,
    `GappedTailsChallenge.rounding_tail,
    `GappedTailsChallenge.normalized_incidence,
    `GappedTailsChallenge.importance_identity,
    `GappedTailsChallenge.exact_thinning,
    `GappedTailsChallenge.clause_forward_identity,
    `GappedTailsChallenge.global_reduction,
    `GappedTailsChallenge.glocal_reduction,
    `GappedTailsChallenge.conditioning_perturbation]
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
