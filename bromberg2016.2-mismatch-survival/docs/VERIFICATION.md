# Verification and research checkpoint

Updated on 2026-11-29.

## Established and checked

The finite-program elimination, direct raw-candidate observation law, background
filter, arbitrary finite-mixture identification, endpoint recovery, heterogeneity
characterization, calibrated-ratio monotonicity, and deterministic ratio-error bound
have complete proof-source bodies. All numbered paper statements have corresponding
Lean draft statements at their stated scope.

Existing exact checks passed for 6,648 counter comparisons; 381 complete sequence
assignments and 158 overlapping pattern probabilities; 12 directly enumerated survival
bins; 200 terminating-prefix identities; 360 population mixtures; 30 rational Prony
recoveries; and 216 error-bound cases. See `checks/verification.json`.

New direct-assembly checks passed for 34,100 complete raw assignments across 125
suffix-conditioned models, 1,550 full mismatch-pattern probabilities, and 375
same-world survival-exit expectations. They compare the recursive mismatch set with
ordinary sequence-coordinate comparisons, check original site-product normalization,
and enumerate the exact expected exit. See `checks/assembly-verification.json`.

Static review checks all 47 Challenge/Solution signatures, byte-identical copied
definitions, Mathlib-only Challenge imports, and the absence of proof admissions or
new axioms in Defs, Main, Assembly, and Solution. Metadata uses the official v0.4 schema.

## Closing the earlier assembly gap

The previous checkpoint correctly recorded an uncomposed bridge between program
assignments and raw-string events. The first timeboxed approach stalled on dependent
`Fin` reindexing. The follow-up replaces that approach with a direct product-world
construction in `lean/MismatchSurvival/Assembly.lean`.

`RawWorld` recursively stores actual site pairs. `rawMass` is their original product
probability, with nonnegativity and total mass one proved. `actualMismatches` computes
the actual comparisons while exposing coordinates backwards. The full mismatch-mask
law is proved by induction under constant conditional row sums; it is not an assumption.

The coordinate theorem identifies this set with ordinary forward-list offset reads,
using a positive offset and a sufficiently long suffix. `offset_word_exit` and
`paired_word_exit` then calculate differences of two ordinary `wordSurvives` indicators
on the same raw sampled string. Arbitrary suffix averaging and finite candidate
grouping lead to `actual_candidates_transform`, without assumed exit-law identities.
Parent and independent agent review found the core product-world induction sound.

The final scope is a finite family of specified candidate marginals. A joint
input-block experiment realizing those marginals is assumed as part of the model;
the source does not construct a whole genomic collection or prove its marginalization.
Candidate dependence is unrestricted when the specified marginals are jointly
realizable, because aggregation uses only finite linearity.

## Verification not performed

Lean compilation, kernel axiom auditing, Comparator, and NanoDa were not run.
These are source-reviewed drafts; elaboration errors may remain. No Palomar
submission, acceptance, human peer review, or exhaustive novelty certification
is claimed. The broader practical SlopeTree question remains partial.
