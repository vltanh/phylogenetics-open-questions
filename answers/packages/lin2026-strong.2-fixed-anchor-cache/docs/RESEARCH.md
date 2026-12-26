# Mathematical and formal scope

Lin v2 §7, p. 23, asks for an improvement over the quartic inverse-distance nonadaptive query bound or a stronger lower bound. Corollary 3 queries every quartet in the sampled union. Corollary 4 caches anchored quartets on the full taxon roster and gives a cubic dependence on the number of taxa for exact reconstruction. The sampled fixed-anchor tester uses the union from §3 and obtains a cubic dependence on inverse distance for ordinary testing. [Lin v2](https://arxiv.org/abs/2608.00987v2)

For each base sample, the comparison tree attaches every outside taxon using its individual anchored decode or a default edge. It depends only on the fixed input and base sample, so the independent verification draws miss all its disagreements with probability at most (1/6). On successful union decoding, all individual restrictions agree. Distinct attachment edges determine the joint restriction by Lin's Lemma 4. [Manuscript](paper.pdf)

Conditioning on the sampled union and the base plus a removed pair fixes the tree used for collision counting. Sampling permutations fixing the anchor make the pair uniform over the nonanchor leaves in the latter set. The collision graph from Lin's Lemma 3 has maximum degree four. Its induced graph after removing the anchor has at most (2(s+1)) edges among (inom{s+1}{2}) possible pairs, so each conditional collision contributes at most (4/s). A union bound over the verification positions gives (24m/s). [Lin v2](https://arxiv.org/abs/2608.00987v2)

The anchored decoder specializes the rooted-triplet BUILD procedure to complete triplet tables. It checks every anchored split against the reconstructed restriction. The Python checks exercise tree-derived caches, direct attachment reconstruction, and exact finite conditional pair counts. All requested query locations are determined before any oracle answer. [Aho et al.](https://doi.org/10.1137/0210030) · [Python checks](../checks/verify.py)

The upper bound addresses the improvement in §7. Lin's ordinary lower bound of order (arepsilon^{-1}log(1/delta)) for the stated confidence range and sufficiently large taxon sets leaves the optimal nonadaptive dependence open. The earlier fixed-outgroup tester of Chang, Lin and Rossmanith has an (n)-dependent query bound. [Lin v2](https://arxiv.org/abs/2608.00987v2) · [Chang, Lin and Rossmanith](https://doi.org/10.1007/s00224-010-9276-5)

| Manuscript step | Lean declaration |
| --- | --- |
| Lemma 3, equal weights of sample fibers given the permutation | `AnchorQuartetsChallenge.symmetric_fiber_mass` |
| Lemma 3, counting eligible collision pairs given the degree bound | `AnchorQuartetsChallenge.collision_after_excluding_anchor` |
| Theorem 1, adding the miss and collision bounds when (s=144m) | `AnchorQuartetsChallenge.one_round_soundness` |
| Theorem 1, cardinality of the anchored cache and verification union | `AnchorQuartetsChallenge.anchored_cache_count` |

The [axiom audit](../lean/scripts/Audit.lean) uses `propext`, `Classical.choice` and `Quot.sound`. Lean, NanoDa and verified Con-Ron accept the [Comparator](../lean/palomar/AnchorQuartets/comparator.json) exports. The actual sampling bijection, attachment geometry, tree decoder, and probabilistic guarantee are proved in the manuscript.
