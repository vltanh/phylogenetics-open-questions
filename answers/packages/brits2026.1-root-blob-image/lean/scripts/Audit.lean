import Lean.Elab.Command
import RootBlobImage.Main
import RootBlobImage.Solution

open Lean Elab Command

namespace RootBlobImageAudit

private def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
private def targets : List Name := [
  ``RootBlobImage.root_reachability_iff,
  ``RootBlobImage.kernel_sum,
  ``RootBlobImage.mul_strict,
  ``RootBlobImage.semi_effective_strict,
  ``RootBlobImage.lift_valid,
  ``RootBlobImage.lift_effective,
  ``RootBlobImage.semi_effective_image_iff,
  ``RootBlobImage.network_reduction,
  ``RootBlobImage.scalar_ratio,
  ``RootBlobImage.internal_unique,
  ``RootBlobImage.semi_quartet_image_iff,
  ``RootBlobImage.boundary_admissible,
  ``RootBlobImage.boundary_not_product,
  ``RootBlobImage.semi_boundary_not_network,
  ``RootBlobImage.jc_all_realized,
  ``RootBlobImage.semi_effective_rate_strict,
  ``RootBlobImage.continuous_boundary_strict,
  ``RootBlobImage.continuous_boundary_valid,
  ``RootBlobImage.rateLift_valid,
  ``RootBlobImage.rateLift_compatible,
  ``RootBlobImage.rateLift_effective,
  ``RootBlobImage.semi_continuous_image_iff,
  ``RootBlobImage.semi_continuous_quartet_image_iff,
  ``RootBlobImage.semi_continuous_boundary_not_network,
  ``RootBlobImage.center_is_arbitrary,
  ``RootBlobImage.network_depends_only_on_center,
  ``RootBlobImage.path_coefficient_gap,
  ``RootBlobImage.path_mixture_factor,
  ``RootBlobImage.path_lift,
  ``RootBlobImage.jc_path_lift,
  ``RootBlobImage.k3_rate_image_iff,
  ``RootBlobImage.jc_marginal,
  ``RootBlobImage.jc_glue,
  ``RootBlobImageChallenge.root_reachability_iff,
  ``RootBlobImageChallenge.kernel_sum,
  ``RootBlobImageChallenge.mul_strict,
  ``RootBlobImageChallenge.semi_effective_strict,
  ``RootBlobImageChallenge.lift_valid,
  ``RootBlobImageChallenge.lift_effective,
  ``RootBlobImageChallenge.semi_effective_image_iff,
  ``RootBlobImageChallenge.network_reduction,
  ``RootBlobImageChallenge.scalar_ratio,
  ``RootBlobImageChallenge.internal_unique,
  ``RootBlobImageChallenge.semi_quartet_image_iff,
  ``RootBlobImageChallenge.boundary_admissible,
  ``RootBlobImageChallenge.boundary_not_product,
  ``RootBlobImageChallenge.semi_boundary_not_network,
  ``RootBlobImageChallenge.jc_all_realized,
  ``RootBlobImageChallenge.semi_effective_rate_strict,
  ``RootBlobImageChallenge.continuous_boundary_strict,
  ``RootBlobImageChallenge.continuous_boundary_valid,
  ``RootBlobImageChallenge.rateLift_valid,
  ``RootBlobImageChallenge.rateLift_compatible,
  ``RootBlobImageChallenge.rateLift_effective,
  ``RootBlobImageChallenge.semi_continuous_image_iff,
  ``RootBlobImageChallenge.semi_continuous_quartet_image_iff,
  ``RootBlobImageChallenge.semi_continuous_boundary_not_network,
  ``RootBlobImageChallenge.center_is_arbitrary,
  ``RootBlobImageChallenge.network_depends_only_on_center,
  ``RootBlobImageChallenge.path_coefficient_gap,
  ``RootBlobImageChallenge.path_mixture_factor,
  ``RootBlobImageChallenge.path_lift,
  ``RootBlobImageChallenge.jc_path_lift,
  ``RootBlobImageChallenge.k3_rate_image_iff,
  ``RootBlobImageChallenge.jc_marginal,
  ``RootBlobImageChallenge.jc_glue]

elab "#audit" : command => do
  for n in targets do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
    unless axs.all (fun a => permitted.contains a) do
      throwError m!"Unpermitted axiom in {n}: {axs}"
  logInfo "Library and Solution declarations passed the transitive axiom check."

end RootBlobImageAudit

#audit
