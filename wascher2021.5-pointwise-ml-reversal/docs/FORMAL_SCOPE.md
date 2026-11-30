# Paper–Lean fidelity and source-review ledger

The paper and Lean describe the same analytic construction. No Lean elaboration or kernel check was performed. This ledger distinguishes explicit formal calculations from standard stochastic-model interpretation; it must accompany the paper and submission.

## Model and target

The candidates are two fully specified balanced MSC quartets with distinct unrooted topologies, identical pair-coalescence rate, and a common JC69 channel. The second candidate has all divergence dates shifted by a positive `Δ≥η`. Genealogy observations include all ranked mergers and coalescence times. Loci are independent; sites within a locus share one genealogy.

This is a finite-sample pointwise-risk result. Parameters are allowed to depend on the prescribed finite number and lengths of loci. It does not settle nuisance-profiled ML, fixed-parameter asymptotic error exponents, or consistency. The positive symmetry discussion is credited standard decision theory and is outside the original-target list.

## Numbered-claim mapping

| Paper | Main Lean declarations | Exact scope |
|---|---|---|
| Lemma 2.1 | `agreement_polynomial`, `agreement_positive`, `agreement_le_one`, `agreement_retention_bound` | Literal 16-term JC pruning sum and exact polynomial, including probability bounds for fidelities in `(0,1]` |
| Lemma 2.2 | `agreement_shift_polynomial`, `agreement_shift_lt`, `constant_alignment_shift_lt`, `fidelity_shift`, `fidelity_strict_range`, `physical_agreement_retention`, `physical_locus_failure_bound` | Strict contraction, powers, and exponential retention for actual edge lengths |
| Lemma 3.1 | `late_density_ratio`, `late_density_strict`, `hazard_gap_identity`, `compatible_hazard_gap_positive`, `compatible_density_ratio`, `compatible_density_strict` | Explicit integrated available-pair exposures for all three compatible histories; exact density ratios and their strictness |
| Lemma 3.2 | `killed_chain_initial`, `killed_chain_derivatives`, `killed_chain_unique`, `cherry_survival_expansion` | Initial conditions, derivative identities, unique global linear-ODE solution, and its survival sum |
| Theorem 3.3 | `compatibility_mass_expansion`, `compatibility_mass_positive`, `compatibility_mass_le_one`, `exponential_tail`, `late_survival_product`, `gene_risk_late_lower`, `ml_error_is_support`, `ml_error_zero_on_winning_support` | Closed-form compatible-support mass and independent-locus power; generic support-to-error identification; zero error under a full winning support |
| Lemma 3.4 | `post_root_length_exact`, `smaller_post_root_bounds` | Four-lineage exponential-waiting-time length sum and smaller-lineage inequalities |
| Theorem 4.1 | `integral_strict_of_pointwise`, `integral_positive_of_pointwise`, `constant_locus_likelihood_lt`, `constant_multilocus_likelihood_lt` | Strictness survives any integrable mixture against a probability measure and finite positive products |
| Lemma 4.2 | `conditional_locus_failure_bound`, `physical_locus_failure_bound`, `locus_failure_bound`, `product_failure_le_sum`, `multilocus_failure_bound`, `ml_error_bound_by_nonconstant`, `ml_error_lower_on_losing_constant` | Retention, integration, union/product bound, and both directions of constant-event containment |
| Theorem 5.1 | `witness_parameters`, `witness_sequence_bound`, `witness_gene_bound`, `arbitrary_pointwise_separation`, `witness_older_sequence_bound`, `arbitrary_risk_crossing` | Exact parameter values, strict positivity, younger error separation, and older alignment-risk lower bound |

There are 48 independently restated targets. Helper lemmas have supplied proofs but need not be separate targets. The copied definitions include `noncomputable section` so real division is handled honestly.

## Stochastic-model boundary

The proof source does not introduce a graph data type for every labeled species tree and does not construct the full MSC measure from that graph. The following standard model facts connect its analytic objects to the experiment:

1. Each permissible pair coalesces at rate `λ`; the density is the product of pair-event rates times exponential integrated exposure. The proof explicitly computes that exposure for every compatible history, rather than assuming its sign.
2. The finite killed-chain forward equations describe the compatible-support probability. The source proves their solution and uniqueness, and connects elementary survival factors to Mathlib's exponential probability measure. The standard finite-state Markov-chain interpretation of those equations is external.
3. Independent loci multiply their compatible-support masses. The corresponding exact risk quantity is defined as the resulting power; a general measurable support-to-ML-event lemma supplies the decision bridge. Its formal convention assigns ties to the younger candidate; actual positive-density observations in the constructed experiment have strict winners.
4. Stationary JC69 pruning gives the literal finite sum used for quartet agreement. An older gene tree is obtained by a taxon relabeling and addition of `Δ` to each pendant edge. The equal constant-pattern probabilities and conditional site independence yield `(C(G)/4)^k`.
5. The expected Kingman waiting time for `j` lineages is `1/(λ choose(j,2))`; at most four lineages persist before the species root. The source checks the resulting mean-length arithmetic.
6. The all-constant alignment event has the product of its locus probabilities. Standard probability normalization and the generic formal event inclusions turn its probability into the risk bounds.

These inputs are stated in the paper, referenced to primary MSC sources, and checked independently where finite computation is possible. They are not custom Lean axioms. They also are not asserted to be a complete formal construction of the MSC experiment.

The final declaration `arbitrary_pointwise_separation` takes an explicit alignment-error upper bound. `arbitrary_risk_crossing` additionally takes the older alignment-error lower bound. The paper proves those bounds by the preceding literal JC calculation, integrals, finite products, mean-length bound, and event inclusions. This explicit assembly boundary is not omitted from the metadata or README.

## Source review

The following interfaces were inspected in pinned Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`:

- Real exponential monotonicity, `exp_natCast_mul`, `add_one_le_exp`, and derivative rules.
- `pow_lt_one₀`, `pow_lt_pow_left₀`, and `pow_le_pow_left₀`.
- Finite product positivity, `prod_lt_prod_of_nonempty₀`, and `prod_le_one₀`.
- `cdf_expMeasure_eq`, `isProbabilityMeasure_expMeasure`, and `cdf_eq_real`.
- `measureReal_compl`, `measureReal_mono`, `measureReal_nonneg`, and `probReal_univ`.
- `integral_pos_iff_support_of_nonneg`, `integral_mono`, integral subtraction and constant multiplication.
- `is_const_of_deriv_eq_zero` for the linear-ODE integrating-factor uniqueness proof.

Independent source review corrected an initially nonexistent probability-normalization lemma name, made the negative exponential power conversion explicit, and supplied positivity and nonzero denominator hypotheses explicitly. These inspections do not establish that Lean elaboration succeeds; that remains pending.

The independent checkers verify both the literal pruning arithmetic and actual allowed-pair history exposures. The coordinator's separate calculation builds the entire 15-state labeled-partition process from population membership, independently of the reduced three-state expression. The full site-pattern calculation also uses a partition process, rather than the positive agreement polynomial. Numerical components are supplementary.
