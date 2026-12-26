# Paper-to-proof map

The table maps the manuscript claims to the Lean library. The Challenge and Solution signatures are generated from these declarations.

| Paper statement | Lean declaration | Module |
| --- | --- | --- |
| Lemma 1: exact independent-parent routing | `TwoCycleChains.cycle_reduction` | `Main.lean` |
| Lemma 1: stochastic nonnegativity | `TwoCycleChains.cycle_nonnegative` | `Main.lean` |
| Lemma 1: normalized routing | `TwoCycleChains.cycle_row_sum` | `Main.lean` |
| Lemma 1 and Theorem 4: strict survival interval | `TwoCycleChains.survive2_strict` | `Main.lean` |
| Theorem 2: exact rooted-history composition | `TwoCycleChains.kernel_multiplication` | `Main.lean` |
| Theorem 2: arbitrary finite chains | `TwoCycleChains.chain_formula` | `Main.lean` |
| Theorem 2: order independence | `TwoCycleChains.chain_permutation` | `Main.lean` |
| Theorem 2: complete kernel coordinates | `TwoCycleChains.kernel_coordinates` | `Main.lean` |
| Corollary 3: arbitrary finite surrounding context | `TwoCycleChains.contextual_equivalence` | `Main.lean` |
| Theorem 4: exact ordinary-edge criterion | `TwoCycleChains.edge_equivalence` | `Main.lean` |
| Theorem 5: strictly positive finite parameters | `TwoCycleChains.mimic_bounds` | `Main.lean` |
| Theorem 5: explicit tree-mimicking family | `TwoCycleChains.mimic_coordinates` | `Main.lean` |
| Theorem 5: equality of complete rooted-history kernels | `TwoCycleChains.mimic_cycle` | `Main.lean` |
| Theorem 5: all lengths and positive spacers | `TwoCycleChains.edge_like_chain` | `Main.lean` |
| Proposition 6: positivity of cancellation witness | `TwoCycleChains.cancellation_bounds` | `Main.lean` |
| Proposition 6: exact cancellation coordinates | `TwoCycleChains.cancellation_coordinates` | `Main.lean` |
| Proposition 6: individually non-tree-like kernels | `TwoCycleChains.cancellation_identity` | `Main.lean` |
| Proposition 6: positive-spacer cancellation | `TwoCycleChains.cancellation_with_spacer` | `Main.lean` |
| Lemma 7: four-lineage edge normalization | `TwoCycleChains.edge4_row_sum` | `Boundary.lean` |
| Lemma 7: grouped parental-assignment normalization | `TwoCycleChains.cycle4_row_sum` | `Boundary.lean` |
| Lemma 7: actual finite rooted-gene completion | `TwoCycleChains.root_middle_values` | `Boundary.lean` |
| Lemma 7: unrooted quintet observation bridge | `TwoCycleChains.root_middle_real` | `Boundary.lean` |
| Theorem 8: exact four-lineage probabilities | `TwoCycleChains.sharp_conditional_values` | `Boundary.lean` |
| Theorem 8: noncommutation gap | `TwoCycleChains.sharp_conditional_gap` | `Boundary.lean` |
| Corollary 9: positive binary graft probability | `TwoCycleChains.no_merge_below_value` | `Boundary.lean` |
| Corollary 9: actual positive quintet difference | `TwoCycleChains.sharp_quintet_gap` | `Boundary.lean` |
| Corollary 9: distinct unrooted quintet distributions | `TwoCycleChains.sharp_quintet_distinction` | `Boundary.lean` |
| Theorem 10: necessary stochastic image conditions | `TwoCycleChains.half_image_forward` | `Image.lean` |
| Theorem 10: constructive positive inverse | `TwoCycleChains.half_image_inverse` | `Image.lean` |
| Theorem 10: complete half-inheritance image | `TwoCycleChains.half_image_iff` | `Image.lean` |
| Theorem 10: uniqueness up to parent exchange | `TwoCycleChains.half_image_unique` | `Image.lean` |
| Corollary 11: certified one-cycle compression | `TwoCycleChains.single_cycle_compression` | `Image.lean` |
| Theorem 12: the actual two-cycle and spacer kernel | `TwoCycleChains.two_kernel_coordinates` | `Image.lean` |
| Theorem 12: open set in all seven input parameters | `TwoCycleChains.collision_region_open` | `Image.lean` |
| Theorem 12: exact positive witness | `TwoCycleChains.count_witness_coordinates` | `Image.lean` |
| Theorem 12: nonempty interior | `TwoCycleChains.count_witness_interior` | `Image.lean` |
| Theorem 12: one-cycle representative throughout the open set | `TwoCycleChains.open_count_equivalence` | `Image.lean` |
| Theorem 13: arbitrary positive cycle count coordinates | `TwoCycleChains.many_kernel_coordinates` | `ArbitraryCount.lean` |
| Theorem 13: open region in all 4n-1 parameters | `TwoCycleChains.many_region_open` | `ArbitraryCount.lean` |
| Theorem 13: exact interior limiting kernel | `TwoCycleChains.padded_many_zero` | `ArbitraryCount.lean` |
| Theorem 13: strict stochastic image interior | `TwoCycleChains.padded_zero_interior` | `ArbitraryCount.lean` |
| Theorem 13: positive representative for every finite cycle count | `TwoCycleChains.many_region_nonempty` | `ArbitraryCount.lean` |
| Theorem 13: one-cycle representative throughout every open region | `TwoCycleChains.arbitrary_count_equivalence` | `ArbitraryCount.lean` |

## Semantic boundaries

The source primitive probabilities are exactly the finite Kingman edge formulas and independent parental routing sums derived in the paper. The `RTree` completion enumerator derives the actual unrooted quintet observation weights through finite rooted mergers. The arbitrary continuation theorem is the formal interface for embedding a chain in a surrounding network. The manuscript supplies the continuous-time NMSC interpretation, general network application, and operation-cost argument.

The open-set results concern the explicit strict polynomial parameter regions. The equality criterion is for complete rooted-history kernels; a particular observed network may identify less.
