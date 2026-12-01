import ScalarSupport.Solution
import Lean

/-! Run only after compilation is authorized and completed. This file has not been run.
The standalone Solution contains all definitions and proofs. The independent Challenge
must never be imported here. Legacy (non-module) Solution exports its proof terms. -/

open Lean Elab Command

namespace ScalarSupportAudit

def declarations : List Name :=
  [``ScalarSupport.Cube,
   ``ScalarSupport.Ratios,
   ``ScalarSupport.factor,
   ``ScalarSupport.totalProduct,
   ``ScalarSupport.leftProduct,
   ``ScalarSupport.rightProduct,
   ``ScalarSupport.otherEvidence,
   ``ScalarSupport.support,
   ``ScalarSupport.corner,
   ``ScalarSupport.Balanced,
   ``ScalarSupport.mscProb,
   ``ScalarSupport.observedProb,
   ``ScalarSupport.profileProb,
   ``ScalarSupport.localPosterior,
   ``ScalarSupport.ProbabilityVector,
   ``ScalarSupport.binaryChannel,
   ``ScalarSupport.fullProfile,
   ``ScalarSupport.alternativeLo,
   ``ScalarSupport.alternativeHi,
   ``ScalarSupport.intervalProfile,
   ``ScalarSupport.baseline,
   ``ScalarSupport.signal,
   ``ScalarSupport.reportedSupport,
   ``ScalarSupport.scalarProfile,
   ``ScalarSupport.mainEvidence,
   ``ScalarSupport.factor_bounds,
   ``ScalarSupport.complement_factor_identity,
   ``ScalarSupport.product_bounds,
   ``ScalarSupport.alternative_product_lower,
   ``ScalarSupport.alternative_sum_upper,
   ``ScalarSupport.aligned_evidence,
   ``ScalarSupport.cube_corner,
   ``ScalarSupport.corner_products,
   ``ScalarSupport.corner_product_identity,
   ``ScalarSupport.left_corner_update,
   ``ScalarSupport.right_corner_update,
   ``ScalarSupport.choose_endpoint,
   ``ScalarSupport.corner_min_weighted,
   ``ScalarSupport.corner_min,
   ``ScalarSupport.totalProduct_pos,
   ``ScalarSupport.evidence_pos,
   ``ScalarSupport.sharp_lower_bound,
   ``ScalarSupport.posterior_corner,
   ``ScalarSupport.threshold_corner_iff,
   ``ScalarSupport.two_sided_sum,
   ``ScalarSupport.upper_bound,
   ``ScalarSupport.equal_of_product_and_sum,
   ``ScalarSupport.optimistic_threshold_iff,
   ``ScalarSupport.exists_best_corner,
   ``ScalarSupport.observed_prob_formula,
   ``ScalarSupport.msc_prob_vector,
   ``ScalarSupport.channel_realization,
   ``ScalarSupport.positive_branch_realization,
   ``ScalarSupport.scalar_profile_sum,
   ``ScalarSupport.signal_interior,
   ``ScalarSupport.high_support_profile,
   ``ScalarSupport.reduction_locus_zero,
   ``ScalarSupport.reduction_locus_one,
   ``ScalarSupport.reduction_locus_two,
   ``ScalarSupport.reduction_profiles,
   ``ScalarSupport.reduction_posterior,
   ``ScalarSupport.general_scalar_posterior,
   ``ScalarSupport.fixed_high_support_no,
   ``ScalarSupport.mainEvidence_pos,
   ``ScalarSupport.high_support_reduction,
   ``ScalarSupport.alternative_interval_properties,
   ``ScalarSupport.interval_coordinate_bounds,
   ``ScalarSupport.feasible_alternatives_iff,
   ``ScalarSupport.baseline_pos,
   ``ScalarSupport.interval_profile_sum,
   ``ScalarSupport.interval_posterior,
   ``ScalarSupport.interval_ratios_and_C,
   ``ScalarSupport.reported_threshold_iff]

def permitted : List Name := [``propext, ``Quot.sound, ``Classical.choice]

elab "#audit_scalar_support" : command => do
  let mut bad : Array Name := #[]
  for n in declarations do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
    if axs.any (!permitted.contains ·) then bad := bad.push n
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms in {bad}"
  logInfo m!"Audited {declarations.length} declarations; standard axioms only."

end ScalarSupportAudit

#audit_scalar_support
