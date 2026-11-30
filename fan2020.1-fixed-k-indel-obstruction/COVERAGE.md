# Paper–Lean correspondence

## Exact status

The mathematical manuscript claims the fixed-global-spectrum obstruction for TKF91. The Lean files are **source-reviewed, uncompiled proof drafts**. The continuation closes the full central-binomial estimate and the actual finite/countable mixture-law and local-overlap bridges. It does **not** formalize the entire TKF91 manuscript.

The standalone Palomar challenge contains **89 targets**. Challenge and Solution have identical statements, declaration order and concrete definitions. Both import only Mathlib; the Solution copies the proof bodies rather than relying on an imported solution library. The library and Solution contain no `sorry`, `admit`, custom axiom, unsafe declaration or `native_decide`. The Challenge's 89 proof holes are intentional. `definition_names` is empty because no definition body is an allowed hole.

## Coverage by numbered paper result

| Paper result | Encoded part | Remaining proof boundary |
| --- | --- | --- |
| Theorem 1, fixed global spectra | Actual finite/countable smoothing and box overlap; exact word-flow and template identities; finite mixture/test algebra | Complete TKF91 construction, actual moments and tag-event bounds, all-size circulation realization, central-box cardinality and geometric-root-window limit remain unassembled or unformalized. |
| Corollary 2, tests and fixed replicate loci | `test_pointwise`, `testing_error_sum`, `common_product`; actual countable mixture normalization is now available | Product-law interpretation, complete countable testing sum and asymptotic estimator consistency remain paper-level bridges. |
| Lemma 3, central binomial mass | **Complete:** `fairBinomial_paper_lower` derives the exact `exp(-16(C+1)^2)/(6 sqrt n)` lower bound from `n ≥ 64(C+1)^2` and the central-window condition. No probability lower bound is assumed. | No mathematical scope gap for this lemma. Lean elaboration/kernel checking has not been run. |
| Lemma 4, conditional binomial smoothing | Exact finite moment inequalities plus normalized finite/countable mixture laws and local overlap in Appendix A.2–A.3. `finite_smoothing` and `countable_smoothing` derive the local binomial bound from numeric conditions. | Derive the good events from the actual conditional moments and tag variances; establish the parameter thresholds and final asymptotic scaling. The good-event mass assumptions are explicit. |
| Lemma 5, integer circulation coordinates | `walkCounts_boundary`, `closed_walk_circulation` prove balance from actual path counts | The all-size integer spanning-tree inverse and Euler realization of adjacent coordinates remain mathematical arguments. Exact code checks cover the documented finite cases. |
| Lemma 6, TKF family support and moments | No end-to-end Lean claim | Independent ancestral families, positive-support witnesses, uniform Yule domination and stationary letter marginals remain paper-level. |
| Lemma 7, template locality and extraction | Exact suffix reader, marker reset, `protected_loop_difference`, `many_word_replacements`, `kmer_template_difference`; finite extraction/residual inequalities | The cycle witnesses come from the paper's Euler construction. Constructing the full countable iid tagged-family law and proving that it equals the actual TKF count law remain open formal bridges. |
| Lemma 8, actual moments | `centered_jensen`, `vector_centered_jensen` encode conditional-moment contraction | The iid-letter overlap-variance calculation, random-length moments, Lipschitz variance identity and TKF moments are not formalized. |
| Corollary 9, fixed-root dichotomy and no immortal link | The same exact mixture and template components | Full corollary and length-threshold converse remain paper-level. |
| Proposition A.1, all-size coordinate bound | **Complete:** central recurrence, squared invariant, both parities, exact adjacent ratios, product estimate, reflection, radius/penalty and uniform lower bound | No mathematical scope gap for the statement; source reviewed, uncompiled. |
| Proposition A.2, actual observation laws | **Complete:** `binomialOutcomeWeight_normalized`, injective shifted map, point-mass identity, finite normalization and `countable_shifted_normalized` with explicit summability before sum interchange | No mathematical scope gap for the stated finite/countable laws; these are not yet identified with the full TKF experiment. |
| Proposition A.3, finite/countable local overlap | **Complete:** `finite_smoothing`, `shifted_binomial_box_overlap`, `countable_smoothing`, `countable_shifted_box_overlap` | The explicit good-event and arithmetic hypotheses must still be derived for TKF91. No local point-mass estimate is an input. |

## Definitions and source representation

`BinomialOutcome n` is the actual finite type of coordinate outcomes `z_j ∈ Fin(n_j+1)`. Its weight is the product of literal binomial probabilities. `shiftedBinomialMass` is the finite sum of those weights whose image equals the requested integer observation. Arbitrary maps from observations to count coordinates are not assumed to normalize; `finite_binomial_box_overlap` is labelled only as an auxiliary coordinate-function inequality.

`countableShiftedMass` is a real infinite sum over revealed histories. Its law hypotheses include nonnegative weights and **`HasSum p 1`**, not just an equality involving a potentially divergent `tsum`. Pointwise summability follows from domination by `p`; joint summability is proved before interchanging history and observation sums. The explicit proof has no finite support truncation.

`WordWalk.lean` stores a suffix of length `width = K−1` in reverse order. The source identifies the literal suffix, emitted word length, marker reset for every width, and exact cumulative increments under arbitrary simultaneous protected replacements.

`lean/palomar/IndelSpectra/target_modules.json` records the source module for every target; v0.4 metadata maps each target to its paper statement or component group.

## Review and execution boundary

Done: mathematical derivation, primary-source audit, independent agent reviews of the central estimate and countable normalization, exact finite/rational checks, separately labelled floating-point sanity checks, source scans, matching Challenge/Solution statements and definitions, schema validation, and PDF rendering/review.

Not done: Lean elaboration or compilation, kernel replay, actual axiom-dependency audit, Comparator or NanoDa execution, publication-priority certification, external Palomar submission, or human peer review. `Audit.lean` is a future entry point, not a completed receipt.

The declared-component package is ready for a Palomar review/build attempt. Full paper–Lean correspondence for the main TKF91 theorem remains unfinished.
