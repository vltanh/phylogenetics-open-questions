# Proof map

The [manuscript](paper.pdf) uses the labels below in [its source](paper.tex).
Each target belongs to `MulticopyScoringDraft`. The [declaration map](theorem-map.tsv)
records the fully qualified proof and target names. The Lean audit follows
proof dependencies through supporting lemmas and compares numbered results
to the references in the corresponding proofs.

## Interpretation

* `Family` has a species label at each leaf. A true flag denotes speciation.
  `negative` counts species corrections at child intersections. The indicator
  specialization of `signedSum` computes descendant counts.
* `selected` counts slots grouped by assignments. `exactWeight` uses
  explicit species sets and `packedWeight` uses color counts.
* `guide` splices a pruned subtree with a ladder of missing taxa.
  `candidates` generates one projection per speciation. The implementation
  includes a root projection for a leaf or duplication as well.
* `Search` is the nonempty expression obtained by unfolding feasible
  transitions. A `Decision` records its selected splits. `twice` supplies
  the native integer weight.
* The recovery statement takes an accepted class interpretation as a hypothesis.
  The finite product law bounds the probability of missing any required witness.

The geometric interpretation of quartet classes and the pure duplication
and loss property use the cited ASTRAL-Pro results. The offline LCA construction,
graph unfolding, runtime estimates, software and model application are outside
the Lean statements.

| Paper label | Target | Proof module | Content |
| --- | --- | --- | --- |
| `lem:inside` | `interior_adjacent_occurrences` | [Adjacent](../lean/MulticopyScoring/Adjacent.lean) | Count adjacent pairs wholly inside a contiguous copy block. |
| `lem:inside` | `descendant_signed_coefficient` | [Adjacent](../lean/MulticopyScoring/Adjacent.lean) | The signed coefficient is the indicator of a positive visit count. |
| `lem:inside` | `descendant_colored_sum` | [Adjacent](../lean/MulticopyScoring/Adjacent.lean) | Group signed coefficients by candidate color. |
| `lem:crossing` | `correction_count` | [Events](../lean/MulticopyScoring/Events.lean) | A correction at every shared child species cancels all extra occurrences. |
| `lem:crossing` | `adjacent_count` | [Events](../lean/MulticopyScoring/Events.lean) | Subtree correction totals agree with interior adjacent pairs. |
| `lem:crossing` | `sparse_events` | [Events](../lean/MulticopyScoring/Events.lean) | The correction count equals the leaf excess over distinct species. |
| `thm:inside` | `signed_identity` | [Events](../lean/MulticopyScoring/Events.lean) | A signed additive pass sums exactly once per distinct species. |
| `thm:inside` | `inside_exact` | [Events](../lean/MulticopyScoring/Events.lean) | The signed color pass yields every descendant intersection. |
| `prop:tags` | `tag_cardinality_test` | [Exterior](../lean/MulticopyScoring/Exterior.lean) | Equality of union size and the sum of sizes detects disjoint children. |
| `prop:tags` | `valid_iff_checked` | [Events](../lean/MulticopyScoring/Events.lean) | The constant signed pass certifies all speciation tags. |
| `lem:outside` | `exterior_pairwise_disjoint` | [Exterior](../lean/MulticopyScoring/Exterior.lean) | Siblings at nested speciation cuts are disjoint. |
| `lem:outside` | `exterior_color_pass` | [Exterior](../lean/MulticopyScoring/Exterior.lean) | A valid sibling update adds intersection counts. |
| `lem:outside` | `exterior_safe` | [Classes](../lean/MulticopyScoring/Classes.lean) | An updated exterior remains disjoint from the child species. |
| `prop:classes` | `class_distinct` | [Classes](../lean/MulticopyScoring/Classes.lean) | Each slot selection contains four distinct species. |
| `prop:classes` | `local_classes` | [Classes](../lean/MulticopyScoring/Classes.lean) | Count the balanced and unbalanced selections by products. |
| `lem:double` | `unbalanced_weight_equivalence` | [Exterior](../lean/MulticopyScoring/Exterior.lean) | Clear the factor of two for an unbalanced assignment. |
| `lem:double` | `doubled_weight` | [Symmetry](../lean/MulticopyScoring/Symmetry.lean) | The doubled local score is the sum over ordered colors. |
| `thm:score` | `batch_exact` | [Classes](../lean/MulticopyScoring/Classes.lean) | The signed and explicit class scores agree on each valid subtree. |
| `thm:score` | `forest_exact` | [Classes](../lean/MulticopyScoring/Classes.lean) | Summation preserves exactness across the input families. |
| `prop:symmetry` | `permute_weight` | [Symmetry](../lean/MulticopyScoring/Symmetry.lean) | The local weight is unchanged by any color permutation. |
| `prop:symmetry` | `permute_forest` | [Symmetry](../lean/MulticopyScoring/Symmetry.lean) | The full packed weight permits canonical ordering of a candidate. |
| `lem:prune` | `pruned_names` | [Prune](../lean/MulticopyScoring/Prune.lean) | Pruning retains exactly the species outside the exclusion set. |
| `lem:prune` | `pruned_proper` | [Prune](../lean/MulticopyScoring/Prune.lean) | The pruned tree is single-copy and has no empty child. |
| `lem:prune` | `complete_guide` | [Prune](../lean/MulticopyScoring/Prune.lean) | Extending by the missing species gives a complete single-copy guide. |
| `thm:guides` | `guide_transition` | [Guides](../lean/MulticopyScoring/Guides.lean) | Pruning a speciation subtree preserves its immediate split. |
| `thm:guides` | `generated_transition` | [Guides](../lean/MulticopyScoring/Guides.lean) | Every witnessed split occurs in a complete candidate guide. |
| `thm:guides` | `candidate_count` | [Guides](../lean/MulticopyScoring/Guides.lean) | Bound guide generation by the number of internal family nodes. |
| `thm:dp` | `transfer_optimality` | [Exterior](../lean/MulticopyScoring/Exterior.lean) | Equal scores on the feasible set transfer optimality. |
| `thm:dp` | `optimal_search` | [Search](../lean/MulticopyScoring/Search.lean) | The split and alternative recurrence attains its optimum. |
| `thm:dp` | `packed_optimal` | [Search](../lean/MulticopyScoring/Search.lean) | Packed inference maximizes the explicit tagged score. |
| `cor:native` | `doubled_score` | [Search](../lean/MulticopyScoring/Search.lean) | Doubling every supplied weight doubles the full score. |
| `cor:native` | `native_optimal` | [Search](../lean/MulticopyScoring/Search.lean) | The doubled objective and final halving preserve the optimizer and score. |
| `thm:margin` | `missed_classes` | [Coverage](../lean/MulticopyScoring/Coverage.lean) | A maximizer misses at most the number of classes contradicting truth. |
| `thm:margin` | `recover` | [Coverage](../lean/MulticopyScoring/Coverage.lean) | A strict class margin identifies the target in the constrained search. |
| `thm:coverage` | `seed_success_bound` | [Exterior](../lean/MulticopyScoring/Exterior.lean) | A bound on missing all seeds gives a success lower bound. |
| `thm:coverage` | `independent_miss` | [Coverage](../lean/MulticopyScoring/Coverage.lean) | Product sampling gives the exact miss probability for one witness. |
| `thm:coverage` | `coverage_bound` | [Coverage](../lean/MulticopyScoring/Coverage.lean) | Observing all required witnesses gives a union bound on recovery. |
