# Statement and proof correspondence

Lean proves the benchmark and missing-case inequalities, decoder score identities, sum-of-pairs loss, sharp rational mixture bounds, path marginals and risk reversal for any positive retained sample length. The paper supplies the sequence construction, interpretation of the emitted graph, mapping to the software objectives and application to published scores. The finite-run theorems assume modal output on each block.

| Paper | Library | Declaration |
|---|---|---|
| Section 1 | [Pairs](../lean/GuideDuration/Pairs.lean) | `benchmark_boundary` |
| Section 1 | [Pairs](../lean/GuideDuration/Pairs.lean) | `benchmark_rounding_certificates` |
| Lemma 1 | [Pairs](../lean/GuideDuration/Pairs.lean) | `weighted_decoder_block_score` |
| Lemma 1 | [Pairs](../lean/GuideDuration/Pairs.lean) | `sp_loss_eq_block_disagreements` |
| Theorem 2 | [Pairs](../lean/GuideDuration/Pairs.lean) | `comparison_formula` |
| Theorem 4 | [Pairs](../lean/GuideDuration/Pairs.lean) | `refresh_reversible` |
| Theorem 3 | [Modal](../lean/GuideDuration/Modal.lean) | `modal_bounds` |
| Theorem 4 | [Mean](../lean/GuideDuration/Mean.lean) | `residual_lower` |
| Theorem 3 | [Sharp](../lean/GuideDuration/Sharp.lean) | `sharp_envelope` |
| Theorem 3 | [Attain](../lean/GuideDuration/Attain.lean) | `envelope_attained` |
| Theorem 2 | [Risk](../lean/GuideDuration/Risk.lean) | `realized_difference` |
| Theorem 4 | [Risk](../lean/GuideDuration/Risk.lean) | `contrast_expansion` |
| Theorem 4 | [Risk](../lean/GuideDuration/Risk.lean) | `history_envelope` |
| Theorem 4 | [Reversal](../lean/GuideDuration/Reversal.lean) | `sign_zones` |
| Theorem 4 | [Reversal](../lean/GuideDuration/Reversal.lean) | `every_sample_length` |
| Theorem 4 | [Reversal](../lean/GuideDuration/Reversal.lean) | `opposite_finite_run_orderings` |
| Section 1 | [Sensitivity](../lean/GuideDuration/Sensitivity.lean) | `score_interval` |
| Section 1 | [Sensitivity](../lean/GuideDuration/Sensitivity.lean) | `robust_guide` |
| Section 1 | [Sensitivity](../lean/GuideDuration/Sensitivity.lean) | `robust_joint` |
| Section 1 | [Sensitivity](../lean/GuideDuration/Sensitivity.lean) | `balanced_cases` |
| Section 2 | [Sensitivity](../lean/GuideDuration/Sensitivity.lean) | `decoder_scores` |

## Risk and frequency

`Pairs` uses residue-pair labels. `risk_block_sum` allows mixed predictions. `comparison_formula` takes the mean decoder frequencies as a law, and `realized_difference` and `contrast_expansion` give the direct link to path-by-path loss. `ModalDecoder` is an input. Section 2 identifies the valid paths and explains the posterior score rule on the alignment construction.

`Modal` proves bounds from integer frequencies. `Sharp` uses normalized frequencies and all modal inequalities. `Mixture` describes the mean visit information and `Attain` constructs the extremal rational mixtures. These attainments allow arbitrary dependence between visits. They need not agree with a prescribed kernel. Real weights follow by the same affine inequalities.

`Paths` normalizes the history weights by summing the last transition and computes every marginal. `Mean` averages these laws over the retained indices. `Risk` applies the mixture bound to each decoded block and sums. `Reversal` treats every positive sample length and specializes to the range $n\ge3$.

## Measurements and assumptions

The losses in [Table 1](https://doi.org/10.1093/bioinformatics/btab555) enter as rational constants. `Sensitivity` handles unobserved cases by a bounded mean and a separate rounding allowance. It also gives the score comparisons for alternative decoders on supported choices. The paper explains how log scores compare products along complete paths. The study's sample paths and wall times are outside the finite-state model.
