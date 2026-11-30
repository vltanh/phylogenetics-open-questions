# Paper–Lean correspondence

## Exact status

The mathematical manuscript claims the fixed-global-spectrum obstruction for TKF91. The Lean files are **source-reviewed, uncompiled drafts for finite components**. They do **not** currently formalize the entire manuscript. This scope mismatch is explicit and must not be described as a full Lean proof of the main result.

The standalone Palomar challenge contains 44 finite targets. Their statements match the Solution source exactly. The solution library contains no `sorry`, `admit`, custom axiom, unsafe declaration or `native_decide`. The Challenge's 44 proof holes are intentional.

## Coverage by numbered paper result

| Paper result | Encoded part | Remaining proof boundary |
| --- | --- | --- |
| Theorem 1, fixed global spectra | `finite_smoothing`, `box_overlap`, `mixture_overlap_lower`, `scale_cancellation`; word-flow and exact template lemmas | Complete TKF91 construction, probability law and moment estimates, full lattice realization, uniform central-binomial estimate, central-box cardinality and geometric-window limit are not all assembled or formalized. |
| Corollary 2, tests and fixed replicate loci | `test_pointwise`, `testing_error_sum`, `common_product` | Countable summation, probability normalization, product-law interpretation and estimator consistency are paper-level bridges. |
| Lemma 3, central binomial mass | `fairBinomial_nonneg`, `fairBinomial_normalized`, `fairBinomial_mode`, `fairBinomial_ratio`, `window_mass_le_mode`, `log_one_sub_lower`, `product_one_sub_lower` | The full uniform bound including moment calculation, integer-window cardinality, offsets and constants is not yet assembled. |
| Lemma 4, conditional binomial smoothing | `tail_mass_mul_le`, `tail_mass_le`, `good_intersection`, `finite_square_jensen`, `centered_jensen`, `vector_centered_jensen`, `coinKernel_lower`, `mixture_lower`, `finite_smoothing` | Finite probability laws are literal finite sums. The countable conditional-law construction, tag variance computation, parameter thresholds and asymptotic scaling remain in prose. The conditional kernel lower bounds are visible hypotheses of the finite theorem. |
| Lemma 5, integer circulation coordinates | `walkCounts_boundary`, `closed_walk_circulation` prove balance from actual path counts | The all-size integer spanning-tree inverse and Euler realization of adjacent circulation coordinates are not formalized. Independent code checks them for the stated finite cases. |
| Lemma 6, TKF family support and moments | No end-to-end Lean claim | Independent ancestral-family construction, support witnesses, uniform Yule domination and stationary letter marginals are mathematical arguments in the paper. |
| Lemma 7, template locality and extraction | `protected_loop_difference`, `protected_loop_endpoint`, `many_word_replacements`, `constant_marker_resets`, `kmer_template_difference`; `extracted_le`, `extracted_nonneg`, `residual_nonneg` | Word-reader identities are exact, including the concrete suffix reader. Their cycle witnesses come from the paper's Euler construction. The finite tagged-mixture algebra is formal; the complete countable iid probability construction is not. |
| Lemma 8, actual moments | `centered_jensen`, `vector_centered_jensen` encode the later conditional-moment contraction | The iid-letter overlap-variance calculation, random-length conditional moments, Lipschitz variance, and TKF family moments are not formalized. |
| Corollary 9, exact fixed-root dichotomy, critical rates, and no immortal link | Same finite overlap and template components | The complete corollary and the length-threshold converse remain paper-level. |

## Reader representation

`WordWalk.lean` stores a suffix of length `width = K−1` in reverse order. `suffix_reader_formula` identifies its state with the literal suffix; `emitted_word_length` confirms emitted words have length `K`. `kmerEmission` can be instantiated by any projected coordinate feature. The marker reset is proved for every width and every marker length at least that width. The arbitrary simultaneous-replacement theorem gives the exact sum of coordinate increments after any collection of template switches.

## What has and has not been verified

Done: hand derivation, primary-source audit, agent cross-review, exact finite checks, source scans, byte-identical Challenge/Solution signatures, schema validation, PDF rendering and visual review.

Not done: Lean elaboration or compilation, kernel replay, actual axiom-dependency audit, Comparator or NanoDa execution, publication-priority certification, external Palomar submission, or human peer review. The `Audit.lean` file is a future audit entry point, not a completed receipt.

The finite-component package is ready for a Palomar review/build attempt. A claim that the **entire TKF91 manuscript** is ready for formal submission would be premature; closing this correspondence boundary is still required.
