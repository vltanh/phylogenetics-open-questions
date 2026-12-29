module
public meta import Lean.Elab.Command
import all NeighborConditioning
import all NeighborConditioning.Blocks
import all NeighborConditioning.Certificates
import all NeighborConditioning.Core
import all NeighborConditioning.Main
import all NeighborConditioning.Solution
import all NeighborConditioning.Spectral

open Lean Elab Command

meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

meta def paperResults : List (String × Name) :=
  [("thm:inverse", ``NeighborConditioning.splitDistance_is_separation),
   ("thm:inverse", ``NeighborConditioning.B_eq_mixed_basis),
   ("thm:inverse", ``NeighborConditioning.B_mul_A),
   ("thm:inverse", ``NeighborConditioning.A_mul_B),
   ("thm:inverse", ``NeighborConditioning.realB_mul_realA),
   ("thm:inverse", ``NeighborConditioning.realA_mul_realB),
   ("thm:spectrum", ``NeighborConditioning.secondCompound_mul),
   ("thm:spectrum", ``NeighborConditioning.B_diagonalization),
   ("thm:spectrum", ``NeighborConditioning.A_diagonalization),
   ("thm:spectrum", ``NeighborConditioning.complete_singular_diagonalization),
   ("cor:conditioning", ``NeighborConditioning.norm_A_exact),
   ("cor:conditioning", ``NeighborConditioning.norm_B_exact_even),
   ("cor:conditioning", ``NeighborConditioning.norm_B_exact_odd),
   ("cor:conditioning", ``NeighborConditioning.conditionNumber_even),
   ("cor:conditioning", ``NeighborConditioning.conditionNumber_odd),
   ("prop:certificates", ``NeighborConditioning.Certificates.primal_dual_identity),
   ("prop:certificates", ``NeighborConditioning.Certificates.weak_duality),
   ("prop:certificates", ``NeighborConditioning.Certificates.kkt_optimal),
   ("prop:certificates", ``NeighborConditioning.Certificates.objective_gap_bound),
   ("prop:certificates", ``NeighborConditioning.Certificates.fitted_error_certificate),
   ("prop:certificates", ``NeighborConditioning.Certificates.coefficient_error_certificate),
   ("prop:certificates", ``NeighborConditioning.Certificates.dual_error_certificate),
   ("prop:certificates", ``NeighborConditioning.Certificates.safe_screen),
   ("cor:circular", ``NeighborConditioning.Certificates.circular_dual_feasible),
   ("prop:stability", ``NeighborConditioning.Certificates.fitted_nonexpansive),
   ("prop:stability", ``NeighborConditioning.Certificates.coefficient_stability),
   ("cor:circular", ``NeighborConditioning.Certificates.circular_inverse_energy),
   ("cor:circular", ``NeighborConditioning.Certificates.circular_lower_energy),
   ("cor:circular", ``NeighborConditioning.Certificates.circular_coefficient_error),
   ("prop:stability", ``NeighborConditioning.Certificates.circular_coefficient_stability),
   ("prop:existence", ``NeighborConditioning.Certificates.loss_min_kkt),
   ("prop:existence", ``NeighborConditioning.Certificates.inverse_kkt_exists),
   ("prop:positive", ``NeighborConditioning.Certificates.safe_positive),
   ("lem:recover", ``NeighborConditioning.Certificates.recover_gradient),
   ("lem:recover", ``NeighborConditioning.Certificates.recover_injective),
   ("lem:unique", ``NeighborConditioning.Certificates.restricted_unique),
   ("lem:assembly", ``NeighborConditioning.Certificates.assemble_blocks),
   ("thm:recovery", ``NeighborConditioning.Certificates.screened_recovery),
   ("lem:faces", ``NeighborConditioning.Certificates.face_unique),
   ("lem:faces", ``NeighborConditioning.Certificates.exact_face_exists)]

elab "#verify_neighborconditioning" : command => do
  let env ← getEnv
  let included : List Name := [`NeighborConditioning, `NeighborConditioning.Blocks, `NeighborConditioning.Certificates, `NeighborConditioning.Core, `NeighborConditioning.Main, `NeighborConditioning.Solution, `NeighborConditioning.Spectral]
  let required : List Name := [`NeighborConditioningChallenge.splitDistance_is_separation, `NeighborConditioningChallenge.B_eq_mixed_basis, `NeighborConditioningChallenge.B_mul_A, `NeighborConditioningChallenge.A_mul_B, `NeighborConditioningChallenge.realB_mul_realA, `NeighborConditioningChallenge.realA_mul_realB, `NeighborConditioningChallenge.secondCompound_mul, `NeighborConditioningChallenge.B_diagonalization, `NeighborConditioningChallenge.A_diagonalization, `NeighborConditioningChallenge.complete_singular_diagonalization, `NeighborConditioningChallenge.norm_A_exact, `NeighborConditioningChallenge.norm_B_exact_even, `NeighborConditioningChallenge.norm_B_exact_odd, `NeighborConditioningChallenge.conditionNumber_even, `NeighborConditioningChallenge.conditionNumber_odd, `NeighborConditioningChallenge.Certificates.primal_dual_identity, `NeighborConditioningChallenge.Certificates.weak_duality, `NeighborConditioningChallenge.Certificates.kkt_optimal, `NeighborConditioningChallenge.Certificates.objective_gap_bound, `NeighborConditioningChallenge.Certificates.fitted_error_certificate, `NeighborConditioningChallenge.Certificates.coefficient_error_certificate, `NeighborConditioningChallenge.Certificates.dual_error_certificate, `NeighborConditioningChallenge.Certificates.safe_screen, `NeighborConditioningChallenge.Certificates.circular_dual_feasible, `NeighborConditioningChallenge.Certificates.fitted_nonexpansive, `NeighborConditioningChallenge.Certificates.coefficient_stability, `NeighborConditioningChallenge.Certificates.circular_inverse_energy, `NeighborConditioningChallenge.Certificates.circular_lower_energy, `NeighborConditioningChallenge.Certificates.circular_coefficient_error, `NeighborConditioningChallenge.Certificates.circular_coefficient_stability, `NeighborConditioningChallenge.Certificates.loss_min_kkt, `NeighborConditioningChallenge.Certificates.inverse_kkt_exists, `NeighborConditioningChallenge.Certificates.safe_positive, `NeighborConditioningChallenge.Certificates.recover_gradient, `NeighborConditioningChallenge.Certificates.recover_injective, `NeighborConditioningChallenge.Certificates.restricted_unique, `NeighborConditioningChallenge.Certificates.assemble_blocks, `NeighborConditioningChallenge.Certificates.screened_recovery, `NeighborConditioningChallenge.Certificates.face_unique, `NeighborConditioningChallenge.Certificates.exact_face_exists]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  let mut seenModules : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      seenModules := seenModules.insert m
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for mod in included do
    unless seenModules.contains mod do
      throwError m!"Missing library or solution module {mod}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  let targets : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut rows : Array String := #[]
  for (label, n) in paperResults do
    unless checked.contains n do throwError m!"Missing proof declaration {n}"
    let uses := resultUses env checked targets n
    rows := rows.push (s!"{label}\t{n}\t{label}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_neighborconditioning
