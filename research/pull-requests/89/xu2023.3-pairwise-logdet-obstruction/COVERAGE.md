# Paper–Lean correspondence

All declarations below are in namespace `PairwiseBlob`. The independent Challenge and Solution repeat the same statements in namespace `PairwiseBlobChallenge`. They are **complete, source-reviewed proof drafts, uncompiled**. The map describes mathematical scope, not an executed kernel verdict.

| Paper claim | Lean declaration(s) | Exact content |
| --- | --- | --- |
| Proposition 2.1, four-cycle | `cycle_graph_certificate` | Nine-vertex binary rooted DAG, nine edges, connectedness by all cuts, no nontrivial single-edge cut, and connected eight-edge switchings |
| Proposition 2.1, triangle | `triangle_graph_certificate` | Same structural conditions, explicit `{A,D,W}` boundary containing only the stem, and connected switchings |
| Lemma 2.2, pair paths | `literal_path_certificates` | Every literal vertex/edge path is simple, has the required endpoints, and avoids the deleted edge |
| Proposition 2.3, four-cycle | `cycle_paths_evaluate` | Exact evaluation of weighted switching path products |
| Proposition 2.3, triangle | `triangle_paths_evaluate` | Exact evaluation of weighted switching path products |
| Lemma 2.2, root paths | `literal_root_path_certificates` | Every literal root-to-leaf path is a simple path in the given switching |
| Proposition 2.4, four-cycle | `cycle_parity_evaluate` | Product over edges appearing an odd number of times among four root paths, averaged over switchings |
| Proposition 2.4, triangle | `triangle_parity_evaluate` | The same literal edge-parity calculation, including cancellation of stem and hybrid-edge factors |
| Theorem 3.1 | `balanced_collision` | Equality of all six arrays under the two shape identities and nonzero denominators |
| Lemma 3.2 | `shape_parameters` | Positive square-root choices, `q<1`, and all three required polynomial identities |
| Lemma 3.3 | `pendant_bounds` | All four inverse pendant factors lie in `(0,1)` under the stated polynomial inequalities |
| Theorem 3.4 | `fourth_order_gap` | Exact fourth-order difference `2abcd(fg-k)`; positivity follows in Theorem 6.3 |
| Proposition 4.1, identities | `cycle_product_gaps` | Exact two quartet-product gaps |
| Proposition 4.1, strictness | `positive_cycle_unique_minimum` | The strict positive-factor hypotheses imply a unique smallest product |
| Proposition 4.2 | `triangle_no_unique_minimum` | `fg<=k` gives no unique minimum |
| Proposition 4.3, relabelling | `unique_minimum_permutation` | Invariance under every permutation of the three quartet products |
| Proposition 4.3, exclusion | `no_cycle_match_nonanomalous` | No equality after any product permutation under the stated positive hypotheses |
| Theorem 4.4 | `attenuate_pendants` | Existence of a common pendant attenuation satisfying all four strict bounds whenever `fg>k` |
| Proposition 5.1 | `pairwise_observables_equal` | Equal coefficient arrays give equal defined JC pair matrices and logDet values; equality for an arbitrary function is substitution |
| Proposition 5.2 | `graft_preserves_equality` | Equality of the exact piecewise decorated kernel for any index type, block map, attachment factors, and within-block kernel |
| Proposition 5.3 | `no_decoder` | Equal observation arguments cannot be mapped to two distinct required outputs |
| Theorem 6.1 | `collision_region_open` | Openness in all nine reduced coordinates |
| Proposition 6.2 | `witness_in_region` | The rational parameter tuple belongs to that strict open region |
| Theorem 6.3, algebra and interiority | `open_region_collision` | Every source point in the region yields interior four-cycle factors, exact pair equality, exact fourth-order gap, and positive gap |
| Proposition 6.4 | `exact_rational_collision` | Equality at the rational witness, the explicit common six-vector, and the two stated fourth moments |

## Composition and background

The network conclusion of Theorem 6.3 combines `open_region_collision` with the two graph certificates, literal path/parity evaluation, and the observation lemma. It is not encoded as a single imported abstract network-identifiability hypothesis. The directed graphs and cut sets are actual finite objects, not boolean labels assigned their claimed properties.

The following are explicitly identified background interpretations rather than additional novel formal theorems:

- For stationary JC, multiplying transition matrices multiplies attenuations, and the nontrivial character expectation is the product of the relevant edge attenuations. Thus literal path and parity expressions describe population observations. The independent checker also verifies this interpretation directly by enumerating both complete rational site laws.
- A connected graph with nine vertices and eight edges is a tree, so the certified simple paths are the unique switching paths.
- The displayed networks are level 1 because each has exactly its listed simple cycle. Contracting that cycle identifies the reduced tree of blobs; nontrivial bridges distinguish the two trees.
- Any root-edge product in `(0,1)` can be split into two factors in `(0,1)` by positive square roots.
- Relabelling four taxa permutes the three quartet pairings. The formal exclusion covers **every** permutation, so it applies to any leaf order or hybrid placement.
- Attaching pendant trees gives the piecewise kernel in Proposition 5.2. The graph fact that new pendant bridges lie within a single attachment block is a written argument, not an encoded graph-operation theorem.
- A nonempty Euclidean open subset of the nine-dimensional source domain cannot be removed by an exceptional set of measure zero or by a proper algebraic exceptional set. The paper uses this to interpret the source-wise generic obstruction, while permitting exceptional admissible alternative parameters.

The universal distance-set conjecture and the network multispecies coalescent model are outside the statements. The paper makes these limits explicit. The formalization contains no claim that full site laws coincide, no statistical independence claim about pair counts, and no assertion that a generic source four-cycle is ambiguous.
