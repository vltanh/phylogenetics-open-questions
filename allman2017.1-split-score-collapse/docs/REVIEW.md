# Review and verification record

## Mathematical review

The problem-owning agent derived the collision certificate, exact weighted empirical matrix, actual JC conditional moment and sample lower bound. The coordinating agent independently derived and checked the simultaneous collision argument, common-component decision bound and positive binary-tree contrast. The entire manuscript was read for scope and mathematical correctness.

Independent agent review checked the recovery and Hoeffding sources against the manuscript: the within/cross gap is `1/32`, half-gap `1/64`, each comparison has two-sided tail `2 exp(−N/2048)`, and a fixed anchor needs `n−1` comparisons. No independence across different taxon comparisons is assumed, and only the central split is claimed to be recovered. No mathematical defect was found in that review.

## Concrete corrections applied

- The implicit `s` parameter of `Finset.card_product_filter_lt` is supplied by name, as required by the pinned source.
- The independent centered-variable map uses `(fun _ => fun x : ℝ => x - p)` so the index binder retains type `Fin N`.
- Real products use the nonnegative-factor theorem `Finset.prod_le_prod₀`.
- The recovery theorem explicitly states `N ≥ 1`, matching its source hypothesis and the sample-average denominator.
- The weighted spectral formula is stated for nonzero reweightings; equality also persists for all-zero weights under the explicitly defined score-zero convention.
- Final PDF review identified an ambiguity between the deterministic certificate on the deduplicated support and the probability event on raw sampled columns. Sections 3–4 now use `G_b^(N)` explicitly on all original column indices before merging. This event implies `D=N`, matching the existing Lean probability statements and justifying the unit-weight score and common bootstrap law. No Lean theorem changed.
- The matrix definition is observed-row/column compression, matching the paper exactly. The paper explains the zero-padding connection to the usual full flattening.
- The first conditional recovery lemma with a supplied tail premise was replaced by an actual application of the existing Mathlib Hoeffding machinery and a fully composed logarithmic-budget theorem.
- Noncomputable real definitions are enclosed in a `noncomputable section`.

## Pinned source inspection

The Lean draft targets `leanprover/lean4:v4.37.0-rc1` and Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Source-level inspection covered the finite restriction/cardinality API, matrix reindex multiplication, Gram/Hermitian spectral roots, characteristic-polynomial roots, finite product-of-sums factorization, Bernoulli inequality, bounded-variable sub-Gaussianity, independent sums, both sub-Gaussian tails, finite real-measure unions, and the required normalization constants.

The proof draft has **not been compiled**. Reading source and API signatures cannot exclude all elaboration or tactic failures. No kernel, axiom audit, Comparator, NanoDa or proof-assistant acceptance claim is made.

## Independent computational checks

`checks/verify.py` records exact outcomes in `checks/verification.json`:

| Category | Cases |
|---|---:|
| Exhaustive collision-certificate equivalences | 5,209 |
| Actual weighted Gram matrices | 756 |
| Direct SVD checks with nontrivial rank-four tails | 60 |
| Exact JC leaf moments | 320 |
| Exact JC matrix compositions | 400 |
| Conditional ancestral/tip outcomes | 33,824 |
| Conditional moment and tail inequalities | 48 |
| Independent site pairs under a literal JC quartet | 65,536 |
| Positive binary-family path inequalities | 2,135 |
| Decision bounds with model-dependent common-event mass | 2,565 |

The code example has sixteen distinct six-taxon columns, pair agreement exactly two, and squared score `3/4` for all ten balanced splits. Weighted and bootstrap-count versions were also checked directly. All probability and Gram computations use exact rational arithmetic; only the separate NumPy SVD cross-checks are numerical.

## Packaging and rendering

The independent Challenge and Solution import only Mathlib. Their definitions and 36 target headers are regenerated from the modular source and compared literally. The Solution retains all 69 theorem bodies and has no proof admissions or added axioms. The 36 Challenge placeholders are intentional independent target statements, not completed proof claims.

The metadata validates against the supplied official v0.4 schema. The paper was typeset twice and all seven pages were rendered for visual review. The final rendering has no unresolved references or overfull boxes. `checks/package.py` produces a deterministic archive and file manifest; byte-level ZIP/manifest checks are part of the final package audit.

No human review or external submission occurred. Model provenance is recorded only as **ChatGPT**, without an unsupported exact model identifier.
