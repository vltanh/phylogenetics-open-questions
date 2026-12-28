# Independent source and mathematical review

Review date: 2026-11-29. An independent research agent reviewed the source scope, endpoint replacement, the maximal-block bridge, the binary formulation, and the reference implementation. This is source review, not Lean compilation, kernel verification, or human peer review.

## Source scope

Darling et al., *Mauve: Multiple Alignment of Conserved Genomic Sequence With Rearrangements* (2004), explicitly states that the anchor-selection stage discards multi-MUMs absent from any input genome. It also uses the nonoverlapping matches remaining after the guide-tree overlap-resolution step. The minimum block weight is nonnegative, and the original weight is the sum of anchor lengths. These facts appear in “Calculating a Guide Tree” and “Selecting a Set of Anchors.”

The signed-permutation input of this package therefore describes that preprocessed all-genome anchoring stage. It does not solve initial match discovery, overlap trimming, repeated-copy selection, or anchoring matches present in only some genomes. Normalizing each marker's orientation against the first genome is legitimate: it changes the naming convention for that marker in every genome and preserves relative orientation.

The source's collinearity description is interpreted in the usual signed-strip sense: a block has a common order up to reversal, and its relative strand is constant within each genome. The paper should make that convention explicit.

## Endpoint replacement

The compression argument is correct under the stated model.

For a fixed endpoint pair, every valid chain has the same interval hull in each genome. Indeed, collinearity puts every internal member between those endpoints, with the appropriate common orientation. Conflict with any other block depends only on these hulls. Replacing a chain by a maximum-score chain with the same endpoints therefore preserves all pairwise separations and improves or preserves its score. It also preserves a lower-threshold condition on that score.

This proof continues to hold for signed rational anchor weights. It does not rely on adding every interior anchor: the longest-path computation can omit negative or incompatible interior anchors. The dynamic-programming predecessor must preserve the left endpoint; the supplied recurrence does this.

The resulting endpoint family is independent of the threshold. Varying the threshold merely removes candidates. The quadratic family bound is valid; since valid endpoints satisfy `left <= right`, the triangular bound is also valid.

## Bridge to maximal LCBs

The standard retained-anchor representation gives two directions.

1. The maximal common-adjacency strips of a retained signed-permutation instance form nonempty collinear blocks with disjoint hulls in every genome.
2. In a union of collinear blocks whose hulls are disjoint in every genome, consecutive selected anchors within one block have no selected anchor between them in any genome. They are therefore common adjacencies. The maximal strips may join several of the supplied blocks, but cannot split one of them.

Consequently the maximal-strip partition is a coarsening of the supplied block partition. If every supplied block has score at least `tau` and `tau >= 0`, each nonempty union of those blocks also has score at least `tau`. This remains true with negative individual anchor scores because it sums complete feasible block scores, not arbitrary extra anchors. The nonnegative-threshold assumption is needed for this coarsening argument: with a negative threshold, merging two feasible negative-score blocks could violate it.

The Lean `Feasible` predicate directly models a hull-separated collinear block cover. The standard source representation and common-adjacency graph bridge should be credited and distinguished from the formalized optimization theorems unless separately formalized. This is a correspondence boundary, not a supplied optimality oracle.

## Binary interval formulation

For each genome and each anchor position, impose that at most one chosen candidate interval contains that position. These constraints are equivalent to pairwise interval disjointness for binary variables: two intersecting closed intervals contain the larger of their left endpoints, which is an input anchor position. Conversely, simultaneous containment violates disjointness.

Thus at most `G*n` rows suffice, with at most `n*(n+1)/2` candidate variables. This counts constraint rows, not nonzero coefficients: there can be `O(G*n^3)` incidences in the explicit matrix. The same construction can use physical coordinates by sampling input anchor positions; it need not scan every nucleotide coordinate.

The supplied LP export correctly includes all genome tracks, including the reference, and uses closed-interval intersection. Rational objective coefficients are scaled exactly to integers. An optimum of the binary formulation expands to a literal retained-anchor solution.

## Algorithm and implementation review

The endpoint preprocessing bound `O(G*n^2 + n^3)` arithmetic/comparison operations is correct: precompute comparability, then perform one DAG longest-path pass per left endpoint. Storing all literal witness chains takes `O(n^3)` space; predecessor-only storage takes `O(n^2)` plus coordinates and comparability.

The branch-and-bound upper bound is valid. Every jointly feasible selection is feasible for the weighted interval-scheduling relaxation in each single genome, so the minimum of those relaxation optima bounds the joint optimum from above. The implementation's predecessor search uses strict separation, matching its closed intervals. Candidate values are nonnegative after the nonnegative threshold filter, including the zero-threshold case. Empty and all-zero optima are handled by the empty solution.

The solver remains exponential in the worst case. The candidate compression is polynomial; no polynomial exact algorithm for the NP-hard general packing problem or production-scale performance has been established.

## Prior art and novelty boundary

The reduction of strip recovery to weighted multiple-interval independent set is established prior work. In particular, Bulteau's dissertation, Chapter 5, Algorithm 5.1, forms one weighted multiple-interval vertex for each prestrip, with interval endpoints at its first and last positions. Bulteau, Fertin and Rusu also develop this framework in the work on maximal strip recovery with gaps.

The candidate contribution here is the exact polynomial endpoint dominance/compression for the stated weighted threshold problem, together with the constructive recurrence and solver. The generic interval-packing framework and existing hardness results must not be presented as new. The targeted literature search did not locate an identical endpoint-compression theorem; it does not establish exhaustive novelty.

## Sources inspected

- Darling et al. (2004), primary full-text searchable article: <https://pmc.ncbi.nlm.nih.gov/articles/PMC442156/> and DOI <https://doi.org/10.1101/gr.2289704>.
- Bulteau, dissertation, Chapter 5: <https://igm.univ-mlv.fr/~bulteau/pdf/these.pdf>.
- Bulteau, Fertin and Rusu, *Maximal strip recovery problem with gaps: Hardness and approximation algorithms*, DOI <https://doi.org/10.1016/j.jda.2012.12.006>.

## Final paper-to-source audit

The final manuscript, `Defs.lean`, `Core.lean`, `Dynamic.lean`, `Geometry.lean`, and submitted theorem signatures were compared independently. The five numbered manuscript results have corresponding source targets, with the following exact boundaries.

- Theorem 1 is supported by `compress_feasible`, `expand_packed`, `retained_score`, and `exact_optimum`. The attained maxima are defined over the actual finite family of valid supports; no optimality oracle is assumed. `sharp_candidate_count` states `2 * card <= n * (n + 1)`, which is equivalent to the manuscript's integer triangular bound. The reference interval prevents repeated endpoint pairs and double counting.
- Lemma 2 is supported by `hasBlock_characterization`, `best_diagonal`, and `inside_hull`. In particular, the cheap feasibility test uses a singleton or the two endpoints themselves; the algorithm does not enumerate subsets to test feasibility.
- Theorem 3 is supported by the remove-last/append-last lemmas, `endpoint_recurrence`, and `recurrence_unique`. The predecessor retains the same left endpoint and has smaller right endpoint. Signed internal scores are therefore handled correctly. `preprocessing_loop_count` checks loop-set cardinalities; the asymptotic storage and bit-cost discussion remains a mathematical analysis, rather than a Lean machine-cost semantics or a refinement proof for the Python solver. This limit is stated in the manuscript.
- Theorem 4 is supported by `compact_binary_model` and `samplePoints_bound`. The formal model indexes the reference by `none` and the additional genomes by `some j`, so the manuscript's total `G` is `M.g + 1`. There are at most `G*n` constraint rows, while explicitly listing all incidences may take `O(G*n^3)` space.
- Corollary 5 is supported by `threshold_family_equal`, `threshold_optimum_equal`, `threshold_antitone`, and the conditional `approximation_transfer`. The manuscript's first sentence should say that two thresholds **retain exactly the same candidate endpoints**; precomputed endpoint values themselves never depend on the threshold. This wording repair was requested from the author during review.

The source LCB/component correspondence remains mathematical background, explicitly outside the Lean graph representation. The finite signed-score coarsening step is separately proved by `coarsening_preserves_threshold` with the required `tau >= 0` assumption. There is no claim of a newly proved hardness result or a polynomial exact global solver.

The credited external `2G` approximation application is valid. The primary SIAM publication page for Bar-Yehuda et al., *Scheduling Split Intervals*, DOI <https://doi.org/10.1137/S0097539703437843>, states a `2t` approximation for weighted packing of unions of at most `t` intervals. Place the genome tracks in disjoint coordinate ranges to obtain `t = G`; eligible candidate values are nonnegative. The new Lean theorem transfers a supplied approximation inequality and does not reprove that external algorithm. The paper makes this distinction explicit.

No material mathematical mismatch was found after the requested threshold-wording repair. The final generated Challenge/Solution correspondence, metadata, and archive integrity remain subject to the coordinating agent's synchronization checks. No Lean compilation, runtime axiom audit, Comparator, NanoDa, external submission, or author endorsement is claimed.
