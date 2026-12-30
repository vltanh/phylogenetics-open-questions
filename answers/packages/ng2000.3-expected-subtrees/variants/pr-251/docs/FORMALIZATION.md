# Formal scope

Lean proves exact reduction via a common anchor, tree geometry, validity, caterpillar witnesses, pointwise penalties and rounding of arbitrary real mixtures to a single order. A failure fraction at most 9ε suffices for the short construction and 8ε for its extension.

Rankings use bounded injective integer positions. The indexed rounding theorem permits repeated constraints. Prefix-free addresses represent tree topologies after suppressing unary vertices. The manuscript derives the complexity consequences from the Betweenness hardness theorems and gives sharp examples for the local averaging rule.

[Paper](paper.pdf) · [Challenge](../lean/palomar/ExpectedSubtrees/Challenge.lean) · [Solution](../lean/palomar/ExpectedSubtrees/Solution.lean) · [Comparator](../lean/palomar/ExpectedSubtrees/comparator.json)

The table lists the library declarations. The corresponding Challenge targets have the same short names in the namespace `ExpectedSubtreesChallenge`.

| Paper | Lean source | Theorem |
| --- | --- | --- |
| Section 2. lcp_of_lt | [Words](../lean/ExpectedSubtrees/Words.lean) | `lcp_of_lt` |
| Section 2. anchor_iff | [Words](../lean/ExpectedSubtrees/Words.lean) | `anchor_iff` |
| Section 2. rank_triplet_iff | [Words](../lean/ExpectedSubtrees/Words.lean) | `rank_triplet_iff` |
| Section 2. pair_forcing | [Probability](../lean/ExpectedSubtrees/Probability.lean) | `pair_forcing` |
| Section 2. support_mean | [Probability](../lean/ExpectedSubtrees/Probability.lean) | `support_mean` |
| Lemma 3. Every positive atom obeys betweenness | [Probability](../lean/ExpectedSubtrees/Probability.lean) | `middle_on_support` |
| Section 2. exactly eight raw requests per constraint | [Reduction](../lean/ExpectedSubtrees/Reduction.lean) | `queryList_length` |
| Section 2. generated request specification | [Reduction](../lean/ExpectedSubtrees/Reduction.lean) | `queryList_spec` |
| Section 2. proper rooted triples | [Reduction](../lean/ExpectedSubtrees/Reduction.lean) | `generated_proper` |
| Theorem 4. coherence iff BETWEENNESS | [Reduction](../lean/ExpectedSubtrees/Reduction.lean) | `coherent_iff_between` |
| Theorem 4. coherence iff two equal-weight trees | [Reduction](../lean/ExpectedSubtrees/Reduction.lean) | `coherent_iff_two` |
| Theorem 5 | [Reduction](../lean/ExpectedSubtrees/Reduction.lean) | `short_penalty` |
| Theorem 5 | [Reduction](../lean/ExpectedSubtrees/Reduction.lean) | `short_error` |
| Theorem 5 | [Reduction](../lean/ExpectedSubtrees/Reduction.lean) | `short_decode` |
| Theorem 6, opposite rankings | [Rounding](../lean/ExpectedSubtrees/Rounding.lean) | `opposite_rankings` |
| Theorem 6, pointwise bounds | [Rounding](../lean/ExpectedSubtrees/Rounding.lean) | `paired_penalty` |
| Theorem 6, constraint-dependent averaging | [Rounding](../lean/ExpectedSubtrees/Rounding.lean) | `weighted_rounding` |
| Theorem 6, uniform error | [Rounding](../lean/ExpectedSubtrees/Rounding.lean) | `uniform_rounding` |
| Corollary 7, finite implication | [Rounding](../lean/ExpectedSubtrees/Rounding.lean) | `constant_gap` |
