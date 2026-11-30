# Verification and research checkpoint

Reviewed on 2026-11-29.

## Established and checked

The finite-program elimination, mismatch-pattern calculation, conditional
background filter, arbitrary finite-mixture identification, endpoint recovery,
heterogeneity characterization, calibrated-ratio monotonicity, and deterministic
ratio-error bound have complete proof-source bodies. The numbered paper statements
use the same finite-program definitions or explicitly stated exit-law hypotheses.

Exact checks passed for 6,648 counter comparisons; 381 complete sequence assignments
and 158 overlapping pattern probabilities; 12 directly enumerated survival bins;
200 terminating-prefix identities; 360 population mixtures; 30 rational Prony
recoveries; and 216 error-bound cases. See `checks/verification.json`.

Independent static review checked all 32 Challenge/Solution signatures, copied
definitions, Mathlib-only Challenge imports, and the absence of proof admissions
or new axioms in the proof library and Solution. Metadata validates against the
official v0.4 schema from `mathlib-initiative/formalization.yaml`. The final
seven-page PDF was rebuilt and every page visually inspected.

## Timeboxed formalization attempt and remaining gate

Two agents independently found that the original source overstated the completeness
of the sequence-to-statistic connection. The source now has the right finite-program,
coordinate, stopping-pattern, expectation-linearity, and grouping lemmas, but their
final composition is not a Lean theorem. A bounded follow-up attempt stopped at
the dependent assignment reindexing rather than introducing an opaque proof.

The missing equality must identify, under the same finite outcome sum,

`sequenceWeight = product of site-pair probabilities × actual terminating-pattern indicator`.

A concrete route is to use a decreasing-coordinate recursive flag program,
reindex its `Fin` assignments into physical coordinates with the fixed trailing
suffix, prove the pointwise product/indicator identity, and then sum
`word_survival_exit` using `stopping_pattern_partition`. This avoids introducing
a separate capped stopping-length definition. The manuscript gives the mathematical
application argument, but this final formal assembly remains open.

Accordingly, `observation_transform` assumes the required adjacent exit identities;
the manuscript states those hypotheses explicitly. No complete raw-sequence Lean
formalization is claimed. The resulting conditional finite-mixture theorem and
its diagnostics are retained as the completed result for this checkpoint.

## Verification not performed

Lean compilation, kernel axiom auditing, Comparator, and NanoDa were not run.
These are source-reviewed drafts; elaboration errors may remain. No Palomar
submission, acceptance, human peer review, or exhaustive novelty certification
is claimed. The broader practical SlopeTree question remains partial.
