module

public meta import Lean.Elab.Command
import all NeighborConditioning.Core
import all NeighborConditioning.Spectral
import all NeighborConditioning.Certificates
import all NeighborConditioning.Main
import all NeighborConditioning.Solution

/-! Future executable dependency audit; it has NOT been run in this session.
After building the project, run `lake env lean scripts/Audit.lean` from lean/.
All proof modules use `import all`, so their proof bodies are available.
The independent Challenge is deliberately not imported.
-/

open Lean Elab Command

namespace NeighborConditioningAudit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def solutionResults : List Name :=
  [``NeighborConditioningChallenge.splitDistance_is_separation,
   ``NeighborConditioningChallenge.B_eq_mixed_basis,
   ``NeighborConditioningChallenge.B_mul_A,
   ``NeighborConditioningChallenge.A_mul_B,
   ``NeighborConditioningChallenge.realB_mul_realA,
   ``NeighborConditioningChallenge.realA_mul_realB,
   ``NeighborConditioningChallenge.secondCompound_mul,
   ``NeighborConditioningChallenge.B_diagonalization,
   ``NeighborConditioningChallenge.A_diagonalization,
   ``NeighborConditioningChallenge.complete_singular_diagonalization,
   ``NeighborConditioningChallenge.norm_A_exact,
   ``NeighborConditioningChallenge.norm_B_exact_even,
   ``NeighborConditioningChallenge.norm_B_exact_odd,
   ``NeighborConditioningChallenge.conditionNumber_even,
   ``NeighborConditioningChallenge.conditionNumber_odd,
   ``NeighborConditioningChallenge.Certificates.primal_dual_identity,
   ``NeighborConditioningChallenge.Certificates.weak_duality,
   ``NeighborConditioningChallenge.Certificates.kkt_optimal,
   ``NeighborConditioningChallenge.Certificates.objective_gap_bound,
   ``NeighborConditioningChallenge.Certificates.fitted_error_certificate,
   ``NeighborConditioningChallenge.Certificates.coefficient_error_certificate,
   ``NeighborConditioningChallenge.Certificates.dual_error_certificate,
   ``NeighborConditioningChallenge.Certificates.safe_screen,
   ``NeighborConditioningChallenge.Certificates.circular_dual_feasible,
   ``NeighborConditioningChallenge.Certificates.fitted_nonexpansive,
   ``NeighborConditioningChallenge.Certificates.coefficient_stability,
   ``NeighborConditioningChallenge.Certificates.circular_inverse_energy,
   ``NeighborConditioningChallenge.Certificates.circular_lower_energy,
   ``NeighborConditioningChallenge.Certificates.circular_coefficient_error,
   ``NeighborConditioningChallenge.Certificates.circular_coefficient_stability]

meta def isLibraryModule (m : Name) : Bool :=
  (`NeighborConditioning).isPrefixOf m && m != `NeighborConditioning.Challenge

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut names : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        names := names.insert c
  return names

elab "#audit_neighbor_conditioning" : command => do
  let env ← getEnv
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  for result in solutionResults do
    let axioms ← liftCoreM <| collectAxioms result
    logInfo m!"{result}: {axioms}"
    if axioms.any (!standardAxioms.contains ·) then
      bad := bad.push result
  for declaration in library do
    let axioms ← liftCoreM <| collectAxioms declaration
    if axioms.any (!standardAxioms.contains ·) then
      bad := bad.push declaration
  unless bad.isEmpty do
    throwError m!"Non-permitted axiom dependencies: {bad}"
  logInfo m!"Executed axiom audit for {solutionResults.length} targets and {library.size} library declarations."

end NeighborConditioningAudit

#audit_neighbor_conditioning
