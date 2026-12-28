# From the manuscript to Lean

The [paper](paper.pdf) numbers results consecutively. The table lists declarations in namespace `TwoCycleChains` grouped by [source](paper.tex) statement and implementation module. Each name has a corresponding target in namespace `TwoCycleChainsChallenge` in [Solution](../lean/palomar/TwoCycleChains/Solution.lean). The [alignment](../lean/formalization.yaml) follows the [Comparator configuration](../lean/palomar/TwoCycleChains/comparator.json).

| Paper | Module | Lean declarations |
| --- | --- | --- |
| Lemma 1 | [Main](../lean/TwoCycleChains/Main.lean) | `cycle_reduction`, `cycle_nonnegative`, `cycle_row_sum`, `survive2_strict` |
| Theorem 2 | [Main](../lean/TwoCycleChains/Main.lean) | `kernel_multiplication`, `chain_formula`, `chain_permutation`, `kernel_coordinates` |
| Corollary 3 | [Main](../lean/TwoCycleChains/Main.lean) | `contextual_equivalence` |
| Theorem 4 | [Main](../lean/TwoCycleChains/Main.lean) | `edge_equivalence` |
| Theorem 5 | [Main](../lean/TwoCycleChains/Main.lean) | `mimic_bounds`, `mimic_coordinates`, `mimic_cycle`, `edge_like_chain` |
| Proposition 6 | [Main](../lean/TwoCycleChains/Main.lean) | `cancellation_bounds`, `cancellation_coordinates`, `cancellation_identity`, `cancellation_with_spacer` |
| Lemma 7 | [Boundary](../lean/TwoCycleChains/Boundary.lean) | `edge4_row_sum`, `cycle4_row_sum`, `root_middle_values`, `root_middle_real` |
| Theorem 8 | [Boundary](../lean/TwoCycleChains/Boundary.lean) | `sharp_conditional_values`, `sharp_conditional_gap` |
| Corollary 9 | [Boundary](../lean/TwoCycleChains/Boundary.lean) | `no_merge_below_value`, `sharp_quintet_gap`, `sharp_quintet_distinction` |
| Theorem 10 | [Image](../lean/TwoCycleChains/Image.lean) | `half_image_forward`, `half_image_inverse`, `half_image_iff`, `half_image_unique` |
| Corollary 11 | [Image](../lean/TwoCycleChains/Image.lean) | `single_cycle_compression` |
| Theorem 12 | [Image](../lean/TwoCycleChains/Image.lean) | `two_kernel_coordinates`, `collision_region_open`, `count_witness_coordinates`, `count_witness_interior`, `open_count_equivalence` |
| Theorem 13 | [ArbitraryCount](../lean/TwoCycleChains/ArbitraryCount.lean) | `many_kernel_coordinates`, `many_region_open`, `padded_many_zero`, `padded_zero_interior`, `many_region_nonempty`, `arbitrary_count_equivalence` |
| Lemma 14 | [Response](../lean/TwoCycleChains/Response.lean) | `edge_response`, `cycle_response` |
| Theorem 15 | [Response](../lean/TwoCycleChains/Response.lean) | `chain_response`, `chain_triple`, `summary_append`, `summary_iff` |
| Theorem 16 | [Probes](../lean/TwoCycleChains/Probes.lean) | `graft3_eq`, `graft4_eq`, `tests_iff` |
| Proposition 17 | [Ordinary](../lean/TwoCycleChains/Ordinary.lean) | `separated_swap` |
| Theorem 18 | [Probes](../lean/TwoCycleChains/Probes.lean) | `replace_by_edge` |
| Theorem 18 | [Ordinary](../lean/TwoCycleChains/Ordinary.lean) | `cycle_identity`, `single_obstruction`, `single_not_edge` |
| Lemma 19 | [MimicWindow](../lean/TwoCycleChains/MimicWindow.lean) | `window_root`, `window_image`, `window_shift` |
| Theorem 20 | [Mimic](../lean/TwoCycleChains/Mimic.lean) | `fixed_coordinates`, `second_coordinates`, `universal_mimic` |
| Lemma 21 | [Rank](../lean/TwoCycleChains/Rank.lean) | `reference_det` |
| Lemma 21 | [Regular](../lean/TwoCycleChains/Regular.lean) | `regular_open`, `regular_dense`, `regular_image` |
| Proposition 22 | [Absorb](../lean/TwoCycleChains/Absorb.lean) | `local_absorption` |
| Theorem 23 | [Ambiguity](../lean/TwoCycleChains/Ambiguity.lean) | `regular_padding`, `generic_extra_cycles` |
| Theorem 24 | [Context](../lean/TwoCycleChains/Context.lean) | `calibrated_probes` |
| Theorem 25 | [Context](../lean/TwoCycleChains/Context.lean) | `distinct_outsiders` |
| Theorem 26 | [Context](../lean/TwoCycleChains/Context.lean) | `indistinguishable_blocks` |

## Mathematical interfaces

[Defs](../lean/TwoCycleChains/Defs.lean) gives the finite Kingman edge tables and independent parental routing. The rooted-forest states distinguish which pair merged first, even after a rooted triple is complete. The continuation in Corollary 3 allows arbitrary finite entry weights and a common continuation functional. The first ordinary-edge criterion and cycle-count ambiguity through Theorem 13 refer to this rooted-triple kernel.

The four-lineage table groups partial forests by merger shape. In Lemma 7 the recursive `RTree` completion enumerates the mergers leading to the outside-middle weights. The conditional order gap in Theorem 8 is multiplied by the probability `1/1024` of singleton entry for Corollary 9. When there are lower mergers the common rooted-triple kernel makes the rest of the difference vanish.

[ResponseDefs](../lean/TwoCycleChains/ResponseDefs.lean) defines `Equivalent` by equality of the rooted-triple matrices and equality of the action of the four-lineage matrices on `profile q` for every real `q`. This profile records the outside-middle event. Equality of full four-lineage matrices is unnecessary. Theorem 15 identifies `Equivalent` with equality of `summary` in the order `(A,B,D,C)`. Theorem 16 identifies it with equality of the finite statistics `tests`. These statistics include the ordinary pre- and post-chain transitions and average over lower mergers. Proposition 17 computes the signed difference for a swap. The adjacent-swap sorting argument for equal spacers is in the paper.

[MimicDefs](../lean/TwoCycleChains/MimicDefs.lean) gives the fixed cycle, scalar window and formulas for the second half-inheritance cycle. Lemma 19 certifies a real root of the survival mismatch, feasibility throughout the window and the strict inequality needed for a positive spacer. Theorem 20 proves existence of parameters strictly between zero and one. Its equivalence uses the entire finite response. The rational bracket alone would not establish this equality.

[BlockDefs](../lean/TwoCycleChains/BlockDefs.lean) represents a cycle followed by an ordinary interval in backward time. The derivative in Lemma 21 is the Fréchet derivative of `blockMap`. Nonvanishing at the reference point and analyticity give a dense open regular set. Proposition 22 and Theorem 23 require both regularity and strictly interior parameters for the original block. For each fixed insertion count, `regular_padding` permits the correcting parameters to remain in any prescribed neighborhood. In `generic_extra_cycles` the replacement is admissible and the outer lists of segments are fixed. A network interpretation uses physical outer segments and ordinary spacers between consecutive cycles.

[ContextDefs](../lean/TwoCycleChains/ContextDefs.lean) compares the calibrated events in the original transition tables with the projections of the signature. Theorems 24 and 25 use positive context factors for survival of pairs, triples and four singletons, and arbitrary fixed outside continuations. Theorem 26 gives regular alternatives in every neighborhood for all sufficiently small positive changes in the four-lineage survival. The signature slope changes while the observable projections stay fixed.

## Interpretation outside Lean

The manuscript derives the finite tables from continuous-time pair rates and explains conditioning on a fixed surrounding network. In particular, exchangeability at a common population gives the reduction to the outside-middle profile for four singleton descendants. With all samples below the chain, one first contracts the entering subtrees to tokens and applies symmetry to those tokens. The paper derives the probe events on the labeled caterpillar and the implication from finite equivalence to equality of arbitrary unrooted quintet marginals. The [executable checks](../checks/response.py) compare those events to enumeration of labeled histories on explicit chains. For Theorem 24 the manuscript derives the calibration coefficients and explains why the readings suffice for every quintet. [Context checks](../checks/context.py) enumerate cases with mergers among outside taxa and with cycles above the stem.

## Dependency check

The [paper routes](paper_routes.tsv) record dependencies by TeX label. The [declaration audit](../lean/scripts/Audit.lean) follows proof terms through local helper declarations and writes `.lake/route_deps.tsv` in the Lean project. The label-level dependency check agrees for the full table. The [verification record](../VERIFICATION.md) gives the local commands.
