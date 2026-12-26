# Verification guide for split recall

The [manuscript](paper.pdf) concerns internal-edge splits with all leaf labels retained on every split. [Shared definitions](../lean/SplitRecall/Defs.lean) specify the graph, transition kernels, observation law and randomized estimators. The [Challenge](../lean/palomar/SplitRecall/Challenge.lean) and [Solution](../lean/palomar/SplitRecall/Solution.lean) share only the definitions and their imports. The proof modules use namespace `SplitRecall` for supporting arguments, `SplitRecallResult` for the paper results and `SplitRecallChallenge` for the public signatures.

## Graph and observation law

The path runs from position zero to \(p+2r+1\). A slot pair indexed by \(j\) in Lean has attachments \(j+1\) and \(j+1+r+p\). Its paper index is \(j+1\). The name `false` denotes block A, and bit `false` places it on the left. At height zero the marker root is itself the observed leaf. The left endpoint is the graph root, and its first pendant leaf is the anchor. An edge's stored side consists of the labels reachable from the root after deleting the edge. Every nontrivial split therefore uses the anchor side.

The theorem `leafLaw_eq_graph` identifies the kernel expression for a site with the sum over every vertex assignment agreeing with the labelled observations, weighted by root mass times the directed edge product. It holds for arbitrary real weights on a finite alphabet. [Address](../lean/SplitRecall/Address.lean) decomposes the block addresses into the root and the two child address sets. [HiddenBlock](../lean/SplitRecall/HiddenBlock.lean) sums out all internal assignments in a block including its stem step. [HiddenEdges](../lean/SplitRecall/HiddenEdges.lean) indexes the edges and assignments by the spine, core tips and named blocks. [Representation](../lean/SplitRecall/Representation.lean) proves the identity after summing over tip values and taking products of the block marginals.

## Theorem map

| Paper | Public Lean targets | Scope |
|---|---|---|
| Lemma 1 | `central_split_family`, `report_packing` | Graph cuts, cardinalities and a bound valid even for incompatible reports |
| Lemma 2 | `cfn_entropy_contraction`, `cfn_entropy_remainder`, `cfn_block_information` | Binary contraction, quadratic loss and the finite block information bound |
| Lemma 3 | `common_leaf_law_stem`, `common_leaf_law` | Support and divergence with or without the stem factor |
| Theorem 4 | `hard_family_parameters`, `polynomial_recall_stem`, `polynomial_recall_lower` | Existence of admissible integers, stationary-channel lower bounds and the positive-entropy specialization |
| Theorem 4 | `cfn_recall_lower`, `critical_recall_lower` | Finite CFN lower bounds for all correlations in the open unit interval and at criticality |
| Section 3 | `equal_input_contraction` | Full-support stationary input with retention parameter in the closed unit interval |
| Proposition 5 | `marker_score_exact`, `marker_score_bounds` | Exact moments and the uniform long-branch second moment bound |
| Proposition 5 | `anchored_recovery_exact`, `critical_recovery`, `anchored_recovery` | Sufficient site counts on the disclosed family |
| Proposition 6 | `split_ball_choose`, `split_ball_count`, `finite_report_bound` | Compatible split encodings, binomial and power-of-two bounds, and a sum of success probabilities |

## Reading the bounds

[Information](../lean/SplitRecall/Information.lean) conditions on observations of positive marginal mass. [Blocks](../lean/SplitRecall/Blocks.lean) proves the stationary block bound under contraction of the reversed channel relative to the given stationary law. The proof combines a product comparison law with the log-sum inequality. [Profile](../lean/SplitRecall/Profile.lean) uses the stronger binary estimate of [Binary](../lean/SplitRecall/Binary.lean). The quadratic remainder gives a lower bound that grows linearly with depth at the critical parameter even when the possible assignments are known.

In [Lower](../lean/SplitRecall/Lower.lean) the bad assignment can depend on the estimator. The data distribution is a product of independent site laws. The report kernel can couple every decision and use all sites. The lower bound assumes the report size limit, the packing inequality and the lower bound on the number of candidate assignments. The parameter theorem provides witnesses with those inequalities. The specific choices by logarithmic rounding and the conversion to asymptotic powers of \(n\) appear in the paper.

The [decoder](../lean/SplitRecall/Decision.lean) compares the sample mean for each block to the left mean minus half the guaranteed gap. In Lean both sides are multiplied by the sample size. Ties choose the left. The pointwise lemma `miss` bounds the fluctuation needed for any wrong bit. The public success event is recall one. Since both the report and the target have exactly the split budget, this event means equality of their split sets. A binary tree is determined by its full split set, as the clade argument in Proposition 6 explains. The upper bound presupposes the candidate family and the correlation.

The [split count](../lean/SplitRecall/Ball.lean) uses compatible oriented internal splits of cardinality \(n-3\). Its hierarchy argument bounds the number of full refinements by deleting a leaf from a minimal nonsingleton clade and bounding the choices for its sibling. [Count](../lean/SplitRecall/Count.lean) allows arbitrary target-dependent distributions over a common finite observation space. The paper explains the correspondence between ordinary labelled binary topologies and their encodings, the total topology count by inserting a leaf, and the asymptotic comparison for finite alphabets. These steps and the cited whole-tree upper bounds are outside Lean.

## Checks

[The checker](../checks/verify.py) traverses actual vertex cuts, enumerates small compatible split systems and tests arbitrary reports of full budget, including incompatible ones. For small parameters it sums the full vertex product directly and compares every leaf probability with a separate recursion over the spine and child boundaries. The examples include asymmetric stationary weights and a nonreversible channel with zero entries. Marginal probabilities, score moments and parameter inequalities use rational arithmetic. Logarithmic divergence, information and the binary contraction remainder use floating-point tolerances. These finite tests supplement the proofs.

[The synchronization script](../lean/scripts/sync.py) generates the formal signatures, configuration and required audit targets. [The axiom audit](../lean/scripts/Audit.lean) imports all proof modules and Solution, checks the public target names and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Challenge alone contains placeholders. The [alignment](../lean/palomar/SplitRecall/formalization.yaml) lists the targets in [Comparator order](../lean/palomar/SplitRecall/comparator.json).
