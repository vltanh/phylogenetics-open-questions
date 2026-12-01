# Exact theorem map

All entries are source-reviewed Lean drafts, not compiled proofs. The paper counts unordered rooted triplets; the parity targets identify these with the explicit oriented cardinality divided by two.

| Paper claim | Library target | Palomar target |
|---|---|---|
| Section 2 / formal scope: unordered displayed-triplet count | `CommonOutgroup.score_eq_sorted` | `CommonOutgroupChallenge.score_eq_sorted` |
| Section 2: unordered input-triplet count | `CommonOutgroup.input_size_eq_sorted` | `CommonOutgroupChallenge.input_size_eq_sorted` |
| Theorem 1 proof: fallback display from a witness cluster | `CommonOutgroup.fallback_display` | `CommonOutgroupChallenge.fallback_display` |
| Theorem 1 proof: injectivity of the actual triple map | `CommonOutgroup.encodePair_injective` | `CommonOutgroupChallenge.encodePair_injective` |
| Theorem 1: lower bound for every feasible cluster family | `CommonOutgroup.common_outgroup_oriented_lower_bound` | `CommonOutgroupChallenge.common_outgroup_oriented_lower_bound` |
| Theorem 1: explicit feasible optimum over all output trees | `CommonOutgroup.common_outgroup_optimum` | `CommonOutgroupChallenge.common_outgroup_optimum` |
| Theorem 1: exact additional-triplet objective | `CommonOutgroup.common_outgroup_extra_optimum` | `CommonOutgroupChallenge.common_outgroup_extra_optimum` |
| Theorem 2: all taxa occur, so the input is nonvacuous | `CommonOutgroup.dense_covered` | `CommonOutgroupChallenge.dense_covered` |
| Theorem 2: all taxa occur, so the input is nonvacuous | `CommonOutgroup.sparse_covered` | `CommonOutgroupChallenge.sparse_covered` |
| Theorem 2: actual pair-graph components give BUILD output | `CommonOutgroup.dense_build` | `CommonOutgroupChallenge.dense_build` |
| Theorem 2: actual pair-graph components give BUILD output | `CommonOutgroup.sparse_build` | `CommonOutgroupChallenge.sparse_build` |
| Theorem 2: feasible BUILD tree and literal displayed-triplet score | `CommonOutgroup.dense_build_score` | `CommonOutgroupChallenge.dense_build_score` |
| Theorem 2: feasible BUILD tree and literal displayed-triplet score | `CommonOutgroup.sparse_build_score` | `CommonOutgroupChallenge.sparse_build_score` |
| Theorem 2: dense source-input cardinality | `CommonOutgroup.dense_input_size` | `CommonOutgroupChallenge.dense_input_size` |
| Theorem 2: linear source-input cardinality | `CommonOutgroup.sparse_input_size` | `CommonOutgroupChallenge.sparse_input_size` |
| Theorem 2: exact optimal and BUILD additional-triplet counts | `CommonOutgroup.dense_extra_scores` | `CommonOutgroupChallenge.dense_extra_scores` |
| Theorem 2, equation (1): exact total-triplet ratio | `CommonOutgroup.total_ratio_identity` | `CommonOutgroupChallenge.total_ratio_identity` |
| Theorem 2: integer witnesses for unbounded extra-triplet loss | `CommonOutgroup.dense_extra_unbounded` | `CommonOutgroupChallenge.dense_extra_unbounded` |
| Corollary 3: exact intersection of the two input-tree triplet sets | `CommonOutgroup.dense_consensus_input` | `CommonOutgroupChallenge.dense_consensus_input` |
| Corollary 3: equality of supertree and local-consensus feasible sets | `CommonOutgroup.dense_consensus_feasible` | `CommonOutgroupChallenge.dense_consensus_feasible` |
| Corollary 3: two valid nonbinary input trees and optimal local consensus | `CommonOutgroup.two_tree_consensus_optimum` | `CommonOutgroupChallenge.two_tree_consensus_optimum` |
| Theorem 2: integer witnesses with linearly many input triplets | `CommonOutgroup.sparse_total_unbounded` | `CommonOutgroupChallenge.sparse_total_unbounded` |

## External boundaries

The standard equivalence of graph trees and cluster hierarchies, the two-step specialization of recursive BUILD to common-outgroup connected components, and RAM runtime analysis are prose arguments/background outside Lean. The Python implementation is independently tested. The known general NP-hardness theorem is credited to the 2018 source. General MinIS approximability is not settled.
