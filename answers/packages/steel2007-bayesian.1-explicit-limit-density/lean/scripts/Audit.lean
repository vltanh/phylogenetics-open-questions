import StarDensity.Kernel
import StarDensity.Solution

#print axioms StarDensityChallenge.scalar_root_existsUnique
#print axioms StarDensityChallenge.scalar_root_bracket
#print axioms StarDensityChallenge.decoded_normalization
#print axioms StarDensityChallenge.equal_logodds_plane_unique
#print axioms StarDensityChallenge.prob1_partial_x
#print axioms StarDensityChallenge.prob1_partial_y
#print axioms StarDensityChallenge.prob2_partial_x
#print axioms StarDensityChallenge.prob2_partial_y
#print axioms StarDensityChallenge.jacobian_identity
#print axioms StarDensityChallenge.jacobian_simplex
#print axioms StarDensityChallenge.jacobian_positive
#print axioms StarDensityChallenge.kernel_derivative_data
#print axioms StarDensityChallenge.kernel_pos
#print axioms StarDensityChallenge.kernelPrime_pos
#print axioms StarDensityChallenge.kernel_negative_bound
#print axioms StarDensityChallenge.kernel_positive_bound
#print axioms StarDensityChallenge.kernelLog_surjective
#print axioms StarDensityChallenge.actual_kernel_inverse
#print axioms StarDensityChallenge.actual_posterior_inverse_exists
#print axioms StarDensityChallenge.actual_kernel_ratio_injective
#print axioms StarDensityChallenge.actual_kernel_jacobian_positive

open Lean Elab Command

elab "#auditStarDensity" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`StarDensity).isPrefixOf moduleName && moduleName != `StarDensity.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditStarDensity
