# Statement and proof correspondence

[Manuscript](paper.pdf) · [Definitions](../lean/AlignmentScores/Defs.lean) · [Targets](../lean/palomar/AlignmentScores/comparator.json) · [Alignment](../lean/palomar/AlignmentScores/formalization.yaml)

The comparison declarations have namespace `AlignmentScores`. Each Solution declaration applies the corresponding result in `AlignmentScoresProof`. The [Challenge](../lean/palomar/AlignmentScores/Challenge.lean) imports only the model definitions.

| Paper | Library result | Meaning |
|---|---|---|
| Theorem 1 | [score_triangle](../lean/AlignmentScores/Triangle.lean) | Sharp relation between total-column score and pair recall |
| Theorem 1 | [score_topology_construction](../lean/AlignmentScores/Construction.lean) | Approximation with prescribed reference and output topologies |
| Theorem 1 | [constant_parsimony](../lean/AlignmentScores/Parsimony.lean) | Constant characters with missing values cost zero |
| Lemma 1 | [constant_padding_likelihood](../lean/AlignmentScores/JC.lean) | Consequence with a log-log remainder |
| Theorem 2 | [split_error_bound](../lean/AlignmentScores/Certificate.lean) | Total support of missed splits |
| Theorem 1 | [pair_card](../lean/AlignmentScores/TriangleCard.lean) | Unordered row-pair count |
| Theorem 1 | [single_outlier](../lean/AlignmentScores/TriangleCard.lean) | Recovery fraction for a single displaced row |
| Theorem 1 | [candidate_bounds](../lean/AlignmentScores/TriangleWidth.lean) | Intersection bounds for occupied row positions |
| Theorem 1 | [precision_dev](../lean/AlignmentScores/Triangle.lean) | Precision and recall gap bounded by width excess |
| Theorem 1 | [missing_edge](../lean/AlignmentScores/Topology.lean) | Distinct binary topologies miss a directed side |
| Theorem 1 | [binary_miss](../lean/AlignmentScores/Split.lean) | Cost of a complete binary character absent from a tree |
| Theorem 1 | [simultaneous_construction](../lean/AlignmentScores/Construction.lean) | Common reference with distinct rows for all prescribed points and trees |
| Theorem 1 | [uniform_construction](../lean/AlignmentScores/Construction.lean) | A cutoff depending only on the reference topology and tolerance across the entire score triangle |
| Lemma 1 | [constant_padding_bound](../lean/AlignmentScores/JC.lean) | Bounded log likelihood error for every positive padding length |
| Theorem 2 | [support_lower](../lean/AlignmentScores/Certificate.lean) | General lower bound for a family of absent split sides |
| Theorem 2 | [missed_count](../lean/AlignmentScores/Certificate.lean) | Count bound from a uniform support threshold |
| Theorem 2 | [missed_internal](../lean/AlignmentScores/Certificate.lean) | Different trees miss an internal split |
| Theorem 2 | [certified_topology](../lean/AlignmentScores/Certificate.lean) | Strict support certifies the full topology |

## Reading the model

`Placement` records a strictly increasing injection per row and rules out empty output columns. Character equality and residue identity play different roles. The score definitions use the input row and residue index. The parsimony and likelihood recurrences use the characters at those positions, with gaps represented by `none`.

A valid `Tree` is binary with every taxon present exactly once. The topology comparison uses both orientations of every edge. `UniqueMinTopology` requires strict victory over every valid tree with a different set of unrooted splits. The construction explicitly requires valid targets. Changing the root within a fixed topology is immaterial to this comparison.

At a leaf the parsimony recurrence assigns penalty $n$ to a conflicting state. A minimizing extension can respect every observation because correcting a leaf changes at most one incident edge. At a singleton root, choosing the observed state costs zero. [JCLower](../lean/AlignmentScores/JCLower.lean) handles these cases for the likelihood lower bound. [Parsimony](../lean/AlignmentScores/Parsimony.lean) counts distinct observed states together with the possible root state of a subtree. [Split](../lean/AlignmentScores/Split.lean) identifies the set of leaves disagreeing with a root state at cost at most one.

## The shared reference

[Block](../lean/AlignmentScores/Block.lean) proves that concatenation preserves order and concatenates the reconstructed columns. [Shift](../lean/AlignmentScores/Shift.lean) gives the scores of an offset block. [Signal](../lean/AlignmentScores/Signal.lean) uses the directed edge list of the reference tree and a string of identical full binary pairs. The reference is common because the length of the candidate edge list depends only on the number of taxa. The singleton edges distinguish all input rows.

[Padding](../lean/AlignmentScores/Padding.lean) separates the complete constant prefix and bounded constant fragments up to permutation. [Limits](../lean/AlignmentScores/Limits.lean) takes the score limits with a fixed signal block. [Transfer](../lean/AlignmentScores/Transfer.lean) proves finiteness of valid trees and transfers a strict parsimony gap to the padded likelihood. The order of quantifiers in `simultaneous_construction` fixes the family of reference columns before the score point, tolerance and candidate tree. A common reference means identical data because the gapless columns determine each row. The proof of `uniform_construction` uses a finite cover in the maximum norm to choose the cutoff before the score point and output topology.

## Common-mechanism likelihood

The optimization is an infimum of negative log likelihood over positive-probability parameterizations of a fixed rooted tree. [JCConstant](../lean/AlignmentScores/JCConstant.lean) controls every edge parameter by the defect in the mass of a complete constant column. [JCUpper](../lean/AlignmentScores/JCUpper.lean) bounds the pruning recursion by powers of that defect. [JCLower](../lean/AlignmentScores/JCLower.lean) uses a common parameter $1/(4m)$, and [JCScale](../lean/AlignmentScores/JCScale.lean) supplies the factorial and Bernoulli bounds. The proof uses no likelihood optimizer or starting branch lengths. Compactness and the interpretation of suppressing a binary root are explained in the manuscript.

## Checks

The [audit](../lean/scripts/Audit.lean) checks every library and Solution declaration with `collectAxioms`. The permitted axioms are propositional extensionality, classical choice and quotient soundness. Local Comparator accepted the Solution against the Challenge with Lean, NanoDa and verified Con-Ron.

The [Python checks](../checks/verify.py) compare residue-level enumeration to overlap formulas and score competing small trees independently of the split tests. Exact fractions test the likelihood bounds at selected parameters. The reported empirical values are published averages. Their causal interpretation and the prospective performance of the certificate remain open.
