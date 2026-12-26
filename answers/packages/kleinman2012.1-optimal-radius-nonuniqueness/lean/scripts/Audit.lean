import RadiusNonuniqueness.Solution
import RadiusNonuniqueness.SourceModel

#print axioms RadiusNonuniquenessChallenge.finite_cone_gap
#print axioms RadiusNonuniquenessChallenge.certified_has_half_radius
#print axioms RadiusNonuniquenessChallenge.mixture_exact_half_radius
#print axioms RadiusNonuniquenessChallenge.bme_has_half_radius
#print axioms RadiusNonuniquenessChallenge.witness_scores
#print axioms RadiusNonuniquenessChallenge.symmetric_counterexample
#print axioms RadiusNonuniquenessChallenge.separating_mixture_unique
#print axioms RadiusNonuniquenessChallenge.nonseparating_identical_scores

open Lean Elab Command

elab "#auditRadiusNonuniqueness" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`RadiusNonuniqueness).isPrefixOf moduleName && moduleName != `RadiusNonuniqueness.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditRadiusNonuniqueness
