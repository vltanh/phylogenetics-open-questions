# Paper–Lean correspondence

Status: complete proof **drafts** for all novel numbered results; source-reviewed and uncompiled. No kernel verification or Comparator result is claimed. Mathematical assumptions are the explicit finite nonnegative weights, finite stochastic branch kernels, and parameter ranges in the paper; no new mass formula or model-specific conclusion appears as a hypothesis.

| Paper | Principal declarations | Meaning |
|---|---|---|
| Theorem 2.1 | `word_sum_length`, `word_law_hasSum`, `word_law_normalized_iff`, `word_law_not_summable` | Actual finite words; finite length sum; all-size convergence and unique normalization |
| Lemma 2.2 | `eraseHidden_inflate`, `run_prefix_injective`, `inflate_injective`, `inflate_surjective_fiber`, `wordWeight_inflate` | Literal `List (Option α)` erasure fibre, not an assumed count |
| Theorem 2.3 | `gap_runs_hasSum`, `erased_mass_hasSum`, `erased_mass_formula`, `erased_mass_as_word_law`, `erased_mass_normalized`, `single_factor_correct_iff` | All placements and every length; exact pushforward marginal and exceptional equality cases |
| Corollary 2.4 | `single_factor_total_mass`, `single_factor_mass_lt_one` | Exact lost mass and strict inequality |
| Proposition 2.5 | `activity_normalized`, `activity_erased_normalized` | A proper generative column law for every finite nonnegative raw weight vector |
| Theorem 3.1 | `labelled_deletion_mask`, `labelled_deletion_geometric_word`, `deletionPattern_bijective`, `deletion_site_independent`, `deletion_site_normalized`, `deletion_history_weight`, `deletion_history_normalized`, `deletion_half_weights`, `deletion_single_homology_probability`, `deletion_single_factor_probability`, `deletion_marginal_disagrees` | Explicit arbitrary-letter mask and every-length marginal in `LetterMarginal`, independent leaf coins and geometric ordered root history, yielding `4/49` versus `1/14` |
| Corollary 3.2 | `deletion_finite_witness`, `short_deletion_fibre`, `short_deletion_mass` | Six actual finite histories, each in the observation fibre, totaling `83/1024` |
| Lemma 4.1 | `inherited_nonneg`, `born_nonneg`, `inherited_gap`, `born_gap`, `inherited_sum`, `born_sum`, `tree_column_sum`, `tree_column_gap` | Actual recursively defined finite leaf-column spaces and letter kernels |
| Lemma 4.2 | `ancestral_mass_bounds`, `ancestral_mass_one_iff`, `branch_mass_one_iff`, `defect_identity`, `defect_nonneg`, `inactive_masses`, `defect_zero_iff` | Additive fork defect and exact one-lineage zero set |
| Theorem 4.3 | `tree_ordered_normalized_iff`, `tree_ordered_mass`, `tree_ordered_diverges` | Assembled all-size law, actual tree recursions, complete ordered-alignment classification |
| Example 4.4 | `two_tip_valid`, `two_tip_masses`, `two_tip_quarter_mass`, `two_tip_half_diverges` | Actual unary two-tip models; ordered mass `9/7` and divergence |

All 76 declarations, including supporting elementary lemmas, are independent Palomar targets. Their source modules are listed in `lean/palomar/ColumnNormalization/target_modules.json`. The generated Solution copies the actual proofs, rather than importing Challenge or trusting a target assertion.

## Definitions and interpretation

`wordLaw` is a nonnegative real mass function on actual lists. `HasSum ... 1` is normalization of its unconditional countable sum. Divergence is represented by `¬Summable`; it is never inferred from a default value of a nonsummable real `tsum`.

`ErasureFiber` is the subtype of complete ordered histories whose actual `filterMap` erases to the specified observation. `inflateEquiv` is constructed from the proved injection and surjection. `erasedMass` sums over this subtype.

`InsertionTree`, `TreeColumn`, `inheritedColumn`, and `bornColumn` are concrete recursive data and functions. The scalar `ancestralMass` and `insertionMass` identities are derived by summing those functions, not supplied as certificates. `singleLineage` chooses one child at every fork and requires the unused whole branch to be inactive, exactly expressing the path support condition.

## Explicit background and exclusions

Mathlib supplies established finite-sum identities, countable sum reindexing, nonnegative summability, and geometric-series facts. The formal project proves the problem-specific word, erasure, tree, and example calculations on top of those results.

The interpretation `d = 1−exp(−μt)` in the deletion-only continuous-time submodel, and finite-time realizability of the scalar pure-insertion examples, are cited standard background from the original model. No continuous-time process is constructed in Lean. The numbered results are finite-time probability statements and do not depend on a new CTMC theorem.

The linear postorder arithmetic observation follows directly from the displayed scalar recursion; a machine-cost model or complexity framework is not formalized. The Python checks are independent reference computations, not extracted verified code.

The branch normalization theorem does not claim anything about an alignment quotient. The corrected arbitrary-weight column law does not claim to retain the original branch conditionals or evolutionary semigroup. These restrictions are part of the paper's statements, not unrecorded formalization gaps.
