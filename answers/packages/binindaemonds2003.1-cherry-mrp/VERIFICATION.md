# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

With a fixed zero outgroup and complete pair characters, Lean derives the parsimony score by minimizing changing edges. The unrestricted optimum, deletion test and strict consensus permit rational signed pair weights. The forcing and binary conclusions use nonnegative weights. The executable treats the latter regime. The source trees have identical taxon sets and only cherries as proper nonsingleton clades. The binary conclusions apply to nonnegative source weights. Larger source clades and incomplete taxon coverage remain open here.

## Argument

A single change realizes its descendant cluster and pendant changes realize every pair. Cherries form a matching. Its star hierarchy attains the weight bound. A required clade separates the matching into independent inside and outside problems. To omit a missing clade under binary refinement, retain an existing crossing pair or combine one inside atom with one outside atom. The resulting conflict survives completion. Nonnegative weights make refinement score nonincreasing.

## Checks

The [independent checker](checks/verify.py) enumerates rooted trees by recursive set partitions. A dynamic program over ancestral states scores each pair character with an explicit zero outgroup. A separate parser reconstructs the delivered trees and checks the strict consensus, the optimum, and the clade constraints on binary refinements. The [report](checks/report.json) records the test scope. The blossom algorithm and its runtime use classical matching results.

## Correspondence

Canonical names are in `CherryMRP`. The independent statements use the
`CherryMRPChallenge` namespace.

| Manuscript statement | Source declarations |
|---|---|
| Source class and arbitrary-weight realization | `star_matching_source`, `source_clusters_eq_cherries`, `profile_score_bridge`, `profile_weight_nonnegative`, `pair_sources_realize` |
| Lemma 1 and score identity | `pair_character_cost`, `mrp_score_identity` |
| Theorem 2, all optimal trees | `minimum_mrp_score`, `optimizer_characterization` |
| Theorem 3, forcing penalty and possibility | `split_number`, `forced_clade_minimum`, `clade_cost_decomposition`, `clade_possible_iff` |
| Theorem 4, exclusion and strict consensus | `forbidden_pair_minimum`, `strict_consensus_characterization` |
| Lemma 5, binary completion/avoidance | `exists_binary_refinement`, `matching_binary_avoiding` |
| Corollary 6, binary equivalence | `binary_optimal_iff`, `binary_minimum_mrp_score`, `binary_forced_clade_minimum`, `binary_forbidden_pair_minimum`, `binary_clade_possible_iff`, `binary_strict_consensus_characterization` |
