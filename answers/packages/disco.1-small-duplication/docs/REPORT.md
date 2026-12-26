# Statement and proof correspondence

Lean checks the small-duplication margin and sample bounds, the ranked-history selection example, exact root and vote tables for both scores, tie probabilities through the ambiguity counts and coefficient formula, geometric moment and tail bounds, and strict wrong-score inequalities from the coupling estimates. The manuscript supplies the genealogy construction, identification of its laws, score interpretation, shape symmetries, conditional coupling steps and candidate inclusion.

| Paper | Library | Declaration |
|---|---|---|
| Theorem 1 | [Core](../lean/DiscoSmallDuplication/Core.lean) | `vote_bound_by_single_species` |
| Theorem 1 | [Core](../lean/DiscoSmallDuplication/Core.lean) | `margin_iff_rate_threshold` |
| Theorem 1 | [Core](../lean/DiscoSmallDuplication/Core.lean) | `coupled_mean_bound` |
| Theorem 1 | [Core](../lean/DiscoSmallDuplication/Core.lean) | `unique_score_maximizer` |
| Theorem 1 | [Risk](../lean/DiscoSmallDuplication/Risk.lean) | `finite_locus_risk` |
| Theorem 1 | [Risk](../lean/DiscoSmallDuplication/Risk.lean) | `centered_locus_moment` |
| Theorem 1 | [Risk](../lean/DiscoSmallDuplication/Risk.lean) | `independent_locus_risk` |
| Theorem 1 | [Risk](../lean/DiscoSmallDuplication/Risk.lean) | `eventual_dominance` |
| Theorem 1 | [Risk](../lean/DiscoSmallDuplication/Risk.lean) | `iid_eventual_dominance` |
| Proposition 2 | [Counts](../lean/DiscoSmallDuplication/Counts.lean) | `five_copy_counts` |
| Proposition 2 | [Counts](../lean/DiscoSmallDuplication/Counts.lean) | `uniform_mother_counts` |
| Table 1 | [Table](../lean/DiscoSmallDuplication/Table.lean) | `trueRoot_tally` |
| Table 1 | [Table](../lean/DiscoSmallDuplication/Table.lean) | `internal_tally` |
| Table 1 | [Table](../lean/DiscoSmallDuplication/Table.lean) | `allEdges_tally` |
| Table 1 | [Scan](../lean/DiscoSmallDuplication/Scan.lean) | `coalescent_start` |
| Table 1 | [Scan](../lean/DiscoSmallDuplication/Scan.lean) | `uniform_start` |
| Table 1 | [Scan](../lean/DiscoSmallDuplication/Scan.lean) | `singleton_symmetry` |
| Section 5 | [Ties](../lean/DiscoSmallDuplication/Ties.lean) | `ambiguity_tally` |
| Section 5 | [Ties](../lean/DiscoSmallDuplication/Ties.lean) | `tie_coefficient` |
| Section 5 | [Ties](../lean/DiscoSmallDuplication/Ties.lean) | `deterministic_separation` |
| Theorem 3 | [Rare](../lean/DiscoSmallDuplication/Rare.lean) | `terminal_birth_tail` |
| Theorem 3 | [Rare](../lean/DiscoSmallDuplication/Rare.lean) | `geometric_copy_moments` |
| Theorem 3 | [Rare](../lean/DiscoSmallDuplication/Rare.lean) | `interior_birth_error` |
| Theorem 3 | [Rare](../lean/DiscoSmallDuplication/Rare.lean) | `terminal_fifth_moment` |
| Theorem 3 | [Rare](../lean/DiscoSmallDuplication/Rare.lean) | `four_species_fifth` |
| Theorem 3 | [Rare](../lean/DiscoSmallDuplication/Rare.lean) | `loss_mark_error` |
| Theorem 3 | [Rare](../lean/DiscoSmallDuplication/Rare.lean) | `conditional_loss_error` |
| Theorem 3 | [Rare](../lean/DiscoSmallDuplication/Rare.lean) | `terminal_birth_coefficient` |
| Theorem 3 | [Rare](../lean/DiscoSmallDuplication/Rare.lean) | `geometric_loss_error` |
| Theorem 3 | [Rare](../lean/DiscoSmallDuplication/Rare.lean) | `interior_birth_expectation` |
| Section 4 | [Bias](../lean/DiscoSmallDuplication/Bias.lean) | `pair_weight_identity` |
| Section 4 | [Bias](../lean/DiscoSmallDuplication/Bias.lean) | `reversed_pair_weight_identity` |
| Section 4 | [Bias](../lean/DiscoSmallDuplication/Bias.lean) | `bias_coefficients` |
| Section 4 | [Bias](../lean/DiscoSmallDuplication/Bias.lean) | `reference_lower` |
| Section 4 | [Bias](../lean/DiscoSmallDuplication/Bias.lean) | `positive_loss_gap` |
| Theorem 3 | [Common](../lean/DiscoSmallDuplication/Common.lean) | `pair_cross_identity` |
| Theorem 3 | [Common](../lean/DiscoSmallDuplication/Common.lean) | `reversed_pair_cross_identity` |
| Theorem 3 | [Common](../lean/DiscoSmallDuplication/Common.lean) | `common_coefficients` |
| Theorem 3 | [Common](../lean/DiscoSmallDuplication/Common.lean) | `common_lower` |
| Theorem 3 | [Common](../lean/DiscoSmallDuplication/Common.lean) | `common_loss_gap` |
| Section 5 | [Deterministic](../lean/DiscoSmallDuplication/Deterministic.lean) | `small_coefficient_lower` |
| Section 5 | [Deterministic](../lean/DiscoSmallDuplication/Deterministic.lean) | `deterministic_loss_gap` |

## Positive region and selection

`Core` injects voting fragments into the copies of a specified species. `coupled_mean_bound` combines the integral estimates proved from the genealogy in Section 2. `Risk` derives centered moments of sums under pairwise independence, the union bound and eventual dominance through the strong law. The sample conditional on species coverage and split inclusion use the conditioning and feasibility arguments in the paper. `Counts` evaluates the conservative tags on a daughter copy and the mother copies in A and B. Its private insertion sort is proved equal to the sort used in the public statement.

## Root and tag rules

The topologies for the terminal-birth analysis carry species labels on individual tips. `RootDefs` suppresses the original root for edge search and enumerates every edge by moving through incident branches. A history retains its multiplicity even when exchanging identical tip labels does not change the displayed tree. `checkedVote` requires agreement between every allowed pruning direction and the anchor class count, including pre-pruning and retained support sizes. `Table` and `Scan` use kernel evaluation. The last field of each certified tally excludes invalid outcomes. The single-species checks include every partition of the within-species copies at the coalescent root for the leading terms.

`Ties` computes the numbers of histories forcing the doubled-species split, admitting it as a choice, ruling it out with a cross vote, or producing no vote. The graph canonicalization and exchange of the singleton taxa in Section 5 identify a common choice probability. `minroots.py` checks that interpretation independently. The final separation estimate assumes a deterministic renaming-equivariant scan with the specified random input presentation.

## Genealogy and contrasts

`Bias` treats populations with rates assigned in pairs. `Common` gives the cross identities for the unequal rates on the same tree and verifies the strict gap for the root conventions of Theorem 3. `Deterministic` applies the smaller coefficient bound from the discrete presentation argument.

`Rare` controls the weighted tail via a binomial convolution, the interior contribution from geometric counts and the loss contribution from marginal fifth moments. The conditional error estimates in `common_loss_gap` and `deterministic_loss_gap` describe comparisons between coupled means. Section 4 supplies the distribution of the lineage counts, preservation under no marks, the merger hazard bound on the short edges and the application to both score rules. The library does not construct the full DLCoal process or authenticate a program's pseudorandom choices.
