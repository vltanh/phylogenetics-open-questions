# Formal scope

Lean proves the reduction on complete binary trees, its restriction semantics and its probability promises, including the variant with interior values a and (1+2a)/3. It checks the explicit input list bound for the construction with certainty triples.

The formal trees are ordered representatives with equality of restrictions up to child swaps. The probability lists may repeat outcomes. The manuscript derives the guard enumeration bound, sharp support lower bound, rational certificate size and complexity classification. It cites graph coloring hardness and rooted compatibility.

[Paper](paper.pdf) · [Challenge](../lean/palomar/ExpectedSubtrees/Challenge.lean) · [Solution](../lean/palomar/ExpectedSubtrees/Solution.lean) · [Comparator](../lean/palomar/ExpectedSubtrees/comparator.json)

Each row gives a principal library declaration used by the Solution and its target in the namespace `ExpectedSubtreesChallenge`.

| Paper | Library | Principal declaration | Target |
| --- | --- | --- |
| Theorem 1 | [Input](../lean/ExpectedSubtrees/Input.lean) | `inputList_feasible_iff_colorable` | `main_reduction` |
| Lemma 2 | [Restriction](../lean/ExpectedSubtrees/Restriction.lean) | `displays_iff_restriction` | `literal_restriction` |
| Lemma 3 | [Trees](../lean/ExpectedSubtrees/Trees.lean) | `display_pair` | `conjunction` |
| Lemma 4, reverse | [Coloring](../lean/ExpectedSubtrees/Coloring.lean) | `gate_marginals_colorable` | `boolean_extraction` |
| Lemma 4, forward | [Coloring](../lean/ExpectedSubtrees/Coloring.lean) | `coloring_gate_marginals` | `four_outcomes` |
| Proposition 5(2) | [Promises](../lean/ExpectedSubtrees/Promises.lean) | `query_confidence` | `confidence_values` |
| Proposition 5(1,3) | [Promises](../lean/ExpectedSubtrees/Promises.lean) | `query_unique` | `input_promises` |
| Proposition 5(1), activity | [Promises](../lean/ExpectedSubtrees/Promises.lean) | `every_taxon_active` | `active_taxa` |
| Proposition 5(4), support | [Promises](../lean/ExpectedSubtrees/Promises.lean) | `four_tree_lift` | `four_tree_certificate` |
| Proposition 5(4), taxa | [Promises](../lean/ExpectedSubtrees/Promises.lean) | `witnessTree_size` | `tree_size` |
| Proposition 5(5) | [Size](../lean/ExpectedSubtrees/Size.lean) | `input_size_bound` | `input_size` |
| Section 4, duplicate records up to child swaps | [QueryIdentity](../lean/ExpectedSubtrees/QueryIdentity.lean) | `query_values_same` | `unordered_probabilities` |
| Theorem 6, canonical guards | [Interior](../lean/ExpectedSubtrees/Interior.lean) | `canonical_guard` | `canonical_guard` |
| Theorem 6, equality on the support | [Interior](../lean/ExpectedSubtrees/Interior.lean) | `interior_guard` | `interior_guard` |
| Theorem 6, pair masses | [Interior](../lean/ExpectedSubtrees/Interior.lean) | `interior_pair_mass` | `interior_pair_mass` |
| Theorem 6, equivalence | [Interior](../lean/ExpectedSubtrees/Interior.lean) | `interior_reduction` | `interior_reduction` |
| Theorem 6, probabilities, compatibility and leaf sizes | [Interior](../lean/ExpectedSubtrees/Interior.lean) | `interior_promises` | `interior_promises` |
| Theorem 6, active taxa | [Interior](../lean/ExpectedSubtrees/Interior.lean) | `interior_active` | `interior_active` |
| Theorem 6, unordered repetitions | [Interior](../lean/ExpectedSubtrees/Interior.lean) | `interior_unordered` | `interior_unordered` |
