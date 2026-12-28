module

public import PosteriorOptimality.Main

-- Run with `lake env lean scripts/Audit.lean` after compilation.
-- No axiom-output claim is made by the static package check.
#print axioms PosteriorOptimality.capacity_symm
#print axioms PosteriorOptimality.capacity_nonneg
#print axioms PosteriorOptimality.flow_cap
#print axioms PosteriorOptimality.accepted_flow_symm
#print axioms PosteriorOptimality.accepted_flow_le
#print axioms PosteriorOptimality.blockFlux_mono
#print axioms PosteriorOptimality.blockFlux_symm
#print axioms PosteriorOptimality.mh_block_capacity
#print axioms PosteriorOptimality.posterior_product_flow
#print axioms PosteriorOptimality.flowEnergy_nonneg
#print axioms PosteriorOptimality.flowEnergy_ignore_diagonal
#print axioms PosteriorOptimality.flowEnergy_mono
#print axioms PosteriorOptimality.flowEnergy_capacity
#print axioms PosteriorOptimality.flowEnergy_compress
#print axioms PosteriorOptimality.mh_energy_domination
#print axioms PosteriorOptimality.energy_sub
#print axioms PosteriorOptimality.score_gap
#print axioms PosteriorOptimality.score_le_poisson
#print axioms PosteriorOptimality.score_at_poisson
#print axioms PosteriorOptimality.score_lift_le
#print axioms PosteriorOptimality.upper_bound_transfer
#print axioms PosteriorOptimality.variance_gap
#print axioms PosteriorOptimality.posterior_variance_optimality
#print axioms PosteriorOptimality.exact_variance_gap
#print axioms PosteriorOptimality.variance_equality_iff
