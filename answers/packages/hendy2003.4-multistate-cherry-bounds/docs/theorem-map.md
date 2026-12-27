# Paper–Lean correspondence

All declarations are in namespace `CherryBounds`. All 36 original targets pass independent **Lean and NanoDa** checks. The complete development audit covers 198 declarations. The standalone Challenge and Solution
expose 36 matching targets, listed exactly in `targets.json`.

| Paper | Exact claim | Source and principal declarations |
|---|---|---|
| Theorem 1 | Concrete latent experiment, finite pruning sum, normalized independent remaining-edge weights, cell mass and swap identities | `Model`: `edge_assignment_probability`, `generative_eq_pruning`, `site_nonnegative`, `pair_probability`, `outside_probability`, `cell_mass`, `cell_swap`, `site_total` |
| Lemma 2 | Exact invariant-cell maximum, all zero-count/zero-probability cases, attainment, coefficient between zero and one | `Likelihood`: `likelihood_score_certificate`; `Orbits`: `symmetric_likelihood_maximum`, `symmetric_relaxation_attainment`, `correction_bounds`, `symmetric_mass_bound` |
| Theorem 3 | All-taxon cherry bound and precise optimality over the independent cell-mass/symmetry relaxation | `Main`: `marginal_likelihood_factorization`, `cherry_likelihood_bound`, `relaxation_exact`, `tree_increment_bound` |
| Corollary 4 | Exact two-state coefficient and inclusion of the four DNA group-based kernels | `Binary`: `binary_zero_correction`, `binary_nonzero_correction`; `Model`: `kimura_probability`, `jc_probability`, `k2p_probability`; `Main`: `four_state_cherry_bound` |
| Theorem 5 | Autocorrelation dominance, existence and characterization of the pool, exact order-constrained optimum | `Model`: `autocorrelation_gap`, `pair_root_dominates`; `Pooling`: `max_mean_pool_exists`, `max_mean_pool_certificate`, `pool_distribution_feasible`, `pooled_relaxation_exact` |
| Theorem 6 | Clipped binomial optimum, actual JC pair law, exact closed-interval maximum and realizing fidelity | `JukesCantor`: `binomial_floor_maximum`, `equal_other_factorization`, `jc_pair_form`, `jc_pair_upper`, `jc_rate_realization`, `jc_pair_exact` |
| Corollary 7 | Valid rejection from marginal upper bounds and an incumbent | `Main`: `pruning_certificate` |

The formal tree bridge uses `Ω = E → G` for assignments to the remaining
edges, with `edgeAssignmentMass` a product of normalized transition kernels.
`parent` and `outside` are the actual observation functions; for a tree these
are differences of `pathSum`s. Independence is proved from the explicit two
additional edge draws. There is no opaque axiom asserting the needed
phylogenetic factorization.

The Python tree parser, sorting, memoization and recursive implementation are
not claimed to be formally extracted. The recurrence uses the proved one-step
certificate and projected counts, and is checked against independent actual
Markov distributions. The operation count and numerical example are described
as implementation analysis and independent computation, not extra Lean theorems.

The correction is sharp over a named relaxation. It need not be attainable by
a single JC/Kimura tree. The order-constrained pair projection is likewise a
relaxation for Kimura; the JC pair theorem separately proves exact attainability
in its closed fidelity interval.
