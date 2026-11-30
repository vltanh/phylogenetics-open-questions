# Verification record

## Executed

- Mathematical and source-level review by the research agent and coordinating agent.
- Exact rational independent graph-based Markov evaluation, permutation-orbit enumeration, triangular inversion and matrix-rank checks: 24 cases, 407 boundary models, 46,680 spectrum coordinates, 46,680 inversion coordinates, and 1,070 words.
- Common-epsilon strict-positivity, stochastic row/root normalization, equivariance and exact interpolation: 650 positive models and 3,920 coordinates, across all tested cases with at most three leaves.
- Complete Challenge/Solution definition and statement synchronization, explicit assumptions, source hygiene, pinned revisions, official v0.4 metadata schema validation and archive byte/hash verification.
- PDF rendered to page images and visually inspected; no clipped equations or overfull lines in the final build.

The mathematical checker uses only `fractions.Fraction` and the Python standard library. It enumerates vertex state assignments in explicit tree graphs, rather than substituting the colored-flag formula being checked. Rational Gaussian elimination confirms the rank of the actual model vectors.

## Not executed

Lean compilation/elaboration, kernel verification, a transitive axiom audit, Comparator or NanoDa. The prepared script `lean/scripts/Audit.lean` is not an audit result. The 20 intentional Challenge admissions are excluded from substantive-proof counts. No independent human review is claimed.
