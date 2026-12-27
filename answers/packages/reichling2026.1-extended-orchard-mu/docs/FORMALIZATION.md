# Proof map

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/WeightedOrchardMu/Challenge.lean) · [Solution](../lean/palomar/WeightedOrchardMu/Solution.lean)

## Compact reconstruction

Theorem 4 is `WeightedOrchardMuChallenge.compact_injective`. The input [Circuit](../lean/WeightedOrchardMu/PeelDefs.lean) has finite child sets, decreasing rank, binary forks, unary charged vertices and labelled sinks. External indegree plus internal indegree is one plus charge. Path counts satisfy the first and last edge recursions including trivial paths. Only the first network needs an order from the sinks. The equality tested is literal multiset equality of external incidence, weighted count and the function of leaf labels. The conclusion supplies a bijection preserving labels, external incidences, arcs and every path count.

* [Front](../lean/WeightedOrchardMu/Front.lean) proves the residual column and weight recursions, positivity and equality under partial reconstruction.
* [Anchors](../lean/WeightedOrchardMu/Anchors.lean) recovers the number of unprocessed parents, the column at a unique parent, the unary cost bound and the binary size test.
* [Peel](../lean/WeightedOrchardMu/Peel.lean) forces the same children and charges in the competing graph. Induction on the order recovers the path matrix on a common indexing.
* [Reindex](../lean/WeightedOrchardMu/Reindex.lean) matches equal row multiplicities and identifies the labelled sinks by unit counts and zero weight. [Compact](../lean/WeightedOrchardMu/Compact.lean) transports the competing graph to the common indexing and derives the isomorphism.

Theorem 5 supplies the graph interpretation in the paper. First and last edge counting give the path equations. The root is external or is the unique maximum with a virtual parent. A complete orchard reduction gives the required order by tracking terminal representatives. The construction of this order from reductions, root simplification and decoding time are manuscript arguments.

## Reduction formulas

[Proofs](../lean/WeightedOrchardMu/Proofs.lean) proves the terminal row calculation of Lemma 1, `terminal_reticulation_weight`, using the [finite graph definitions](../lean/WeightedOrchardMu/Defs.lean). The target `retained_endpoint_weight_loss` proves the arithmetic of Lemma 2 when the original indegree is at least three and the number of deleted paths is bounded by the old count. It takes those path counts as input.

The [graph predicates](../lean/WeightedOrchardMu/OpenGoals.lean) describe same-move transport and recovery directly from natural-number vertex sets and the reduction sequence. They are propositions without Lean proofs in this model. The manuscript gives the corresponding arguments in Lemmas 1 and 2 and Theorem 3. The [checker](../checks/verify.py) tests the examples, the recognition and reduction rules and the compact decoder. The example collisions are outside the kernel proof.
