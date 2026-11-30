# Verification record

## Status

**Partial** for the all-group question; **Claimed** for the Young and Johnson family theorems. All Lean proofs remain source-reviewed and uncompiled.

## Executed

- Mathematical and source-level review by the research agent and coordinating agent.
- Exact rational independent graph-based Markov evaluation, permutation-orbit enumeration, triangular inversion and matrix-rank checks: 24 cases, 407 boundary models, 46,680 spectrum coordinates, 46,680 inversion coordinates, and 1,070 words.
- Common-epsilon strict-positivity, stochastic row/root normalization, equivariance and exact interpolation: 650 positive models and 3,920 coordinates, across all tested cases with at most three leaves.
- Johnson exact arithmetic over `Q[m]`: 432 table entries, 27 annihilator identities and 225 inverse-product entries. Polynomial certificate data match the Lean tables exactly.
- Independent Johnson adjacent-transposition orbits at `m=6,7,8`: 34,588 words, 16 orbits and rank 15 in each case; 144 literal binary-tree contraction coordinates; 405 strictly positive stochastic models and 1,296 interpolation coordinates; normalized interior witnesses of mass one with nonzero relation.
- Complete Challenge/Solution definition and statement synchronization, explicit assumptions, source hygiene, pinned revisions, official v0.4 metadata schema validation and archive byte/hash verification.
- PDF rendered to page images and visually inspected; no clipped equations or overfull lines in the final build.

Both mathematical checkers use only `fractions.Fraction` and the Python standard library. It enumerates vertex state assignments in explicit tree graphs, rather than substituting the colored-flag formula being checked. Rational Gaussian elimination confirms the rank of the actual model vectors.

## Not executed

Lean compilation/elaboration, kernel verification, a transitive axiom audit, Comparator or NanoDa. The prepared script `lean/scripts/Audit.lean` is not an audit result. The 31 intentional Challenge admissions are excluded from substantive-proof counts. No independent human review is claimed.
