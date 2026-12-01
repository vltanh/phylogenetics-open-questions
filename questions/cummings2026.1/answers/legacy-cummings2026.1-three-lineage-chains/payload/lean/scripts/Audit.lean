module

public meta import Lean.Elab.Command
import all TwoCycleChains.Defs
import all TwoCycleChains.Main
import all TwoCycleChains.Boundary
import all TwoCycleChains.Image
import all TwoCycleChains.ArbitraryCount
import all TwoCycleChains.Solution

open Lean Elab Command

meta def auditNames : List Name := [
  ``TwoCycleChains.cycle_reduction,
  ``TwoCycleChains.cycle_nonnegative,
  ``TwoCycleChains.cycle_row_sum,
  ``TwoCycleChains.survive2_strict,
  ``TwoCycleChains.kernel_multiplication,
  ``TwoCycleChains.chain_formula,
  ``TwoCycleChains.chain_permutation,
  ``TwoCycleChains.kernel_coordinates,
  ``TwoCycleChains.contextual_equivalence,
  ``TwoCycleChains.edge_equivalence,
  ``TwoCycleChains.mimic_bounds,
  ``TwoCycleChains.mimic_coordinates,
  ``TwoCycleChains.mimic_cycle,
  ``TwoCycleChains.edge_like_chain,
  ``TwoCycleChains.cancellation_bounds,
  ``TwoCycleChains.cancellation_coordinates,
  ``TwoCycleChains.cancellation_identity,
  ``TwoCycleChains.cancellation_with_spacer,
  ``TwoCycleChains.edge4_row_sum,
  ``TwoCycleChains.cycle4_row_sum,
  ``TwoCycleChains.root_middle_values,
  ``TwoCycleChains.root_middle_real,
  ``TwoCycleChains.sharp_conditional_values,
  ``TwoCycleChains.sharp_conditional_gap,
  ``TwoCycleChains.no_merge_below_value,
  ``TwoCycleChains.sharp_quintet_gap,
  ``TwoCycleChains.sharp_quintet_distinction,
  ``TwoCycleChains.half_image_forward,
  ``TwoCycleChains.half_image_inverse,
  ``TwoCycleChains.half_image_iff,
  ``TwoCycleChains.half_image_unique,
  ``TwoCycleChains.single_cycle_compression,
  ``TwoCycleChains.two_kernel_coordinates,
  ``TwoCycleChains.collision_region_open,
  ``TwoCycleChains.count_witness_coordinates,
  ``TwoCycleChains.count_witness_interior,
  ``TwoCycleChains.open_count_equivalence,
  ``TwoCycleChains.many_kernel_coordinates,
  ``TwoCycleChains.many_region_open,
  ``TwoCycleChains.padded_many_zero,
  ``TwoCycleChains.padded_zero_interior,
  ``TwoCycleChains.many_region_nonempty,
  ``TwoCycleChains.arbitrary_count_equivalence,
  ``TwoCycleChainsChallenge.cycle_reduction,
  ``TwoCycleChainsChallenge.cycle_nonnegative,
  ``TwoCycleChainsChallenge.cycle_row_sum,
  ``TwoCycleChainsChallenge.survive2_strict,
  ``TwoCycleChainsChallenge.kernel_multiplication,
  ``TwoCycleChainsChallenge.chain_formula,
  ``TwoCycleChainsChallenge.chain_permutation,
  ``TwoCycleChainsChallenge.kernel_coordinates,
  ``TwoCycleChainsChallenge.contextual_equivalence,
  ``TwoCycleChainsChallenge.edge_equivalence,
  ``TwoCycleChainsChallenge.mimic_bounds,
  ``TwoCycleChainsChallenge.mimic_coordinates,
  ``TwoCycleChainsChallenge.mimic_cycle,
  ``TwoCycleChainsChallenge.edge_like_chain,
  ``TwoCycleChainsChallenge.cancellation_bounds,
  ``TwoCycleChainsChallenge.cancellation_coordinates,
  ``TwoCycleChainsChallenge.cancellation_identity,
  ``TwoCycleChainsChallenge.cancellation_with_spacer,
  ``TwoCycleChainsChallenge.edge4_row_sum,
  ``TwoCycleChainsChallenge.cycle4_row_sum,
  ``TwoCycleChainsChallenge.root_middle_values,
  ``TwoCycleChainsChallenge.root_middle_real,
  ``TwoCycleChainsChallenge.sharp_conditional_values,
  ``TwoCycleChainsChallenge.sharp_conditional_gap,
  ``TwoCycleChainsChallenge.no_merge_below_value,
  ``TwoCycleChainsChallenge.sharp_quintet_gap,
  ``TwoCycleChainsChallenge.sharp_quintet_distinction,
  ``TwoCycleChainsChallenge.half_image_forward,
  ``TwoCycleChainsChallenge.half_image_inverse,
  ``TwoCycleChainsChallenge.half_image_iff,
  ``TwoCycleChainsChallenge.half_image_unique,
  ``TwoCycleChainsChallenge.single_cycle_compression,
  ``TwoCycleChainsChallenge.two_kernel_coordinates,
  ``TwoCycleChainsChallenge.collision_region_open,
  ``TwoCycleChainsChallenge.count_witness_coordinates,
  ``TwoCycleChainsChallenge.count_witness_interior,
  ``TwoCycleChainsChallenge.open_count_equivalence,
  ``TwoCycleChainsChallenge.many_kernel_coordinates,
  ``TwoCycleChainsChallenge.many_region_open,
  ``TwoCycleChainsChallenge.padded_many_zero,
  ``TwoCycleChainsChallenge.padded_zero_interior,
  ``TwoCycleChainsChallenge.many_region_nonempty,
  ``TwoCycleChainsChallenge.arbitrary_count_equivalence
]

elab "#audit" : command => do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in auditNames do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
    unless axs.all (fun a => allowed.contains a) do
      throwError m!"non-standard axioms for {n}: {axs}"

#audit
