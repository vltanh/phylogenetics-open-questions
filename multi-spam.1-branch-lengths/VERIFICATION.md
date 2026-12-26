# Verification

Date: 29 November 2026 (America/Chicago).

## Checks run

`python checks/verify.py` passed:

- 1,098 exhaustive failure graphs on two to five taxa; complete four-letter replacement enumeration for up to four taxa and constructive C/G rejection certificates for every unsafe graph.
- 304 threshold/offset and feasibility cases, including non-strict versus strict score boundaries.
- All 4,096 worlds for a nonuniform rational two-taxon DNA law with three sites: raw mismatch `3/4`, ordinary accepted mismatch `5/13`, corrected population ratio exactly `3/4`.
- All 3,125 worlds of the reference-success counterexample: score-only correction gives `1/10`; successful-anchor weighting gives `4/43`.
- 100 exact rational quartet branch inversions; numerical five-edge reconstruction within floating-point error; deficient coverage is rejected.

These finite checks exercise distinct mathematical risks. They are not a substitute for the general graph and probability proofs.

## Lean and Palomar

The mathematical source is a draft reviewed against Mathlib v4.37.0-rc1 source APIs. The parent independently reviewed the graph necessity argument, actual product-law bridge, paper scope, and relevant pinned Mathlib APIs. Static audit checks standalone Challenge imports, exact definition and target-signature mirrors, absence of source admissions/new axioms, and official schema validity. Challenge intentionally has proof holes; Solution supplies source theorem references. No Lean compiler, kernel axiom audit, Comparator or NanoDa was run.

## Scope

The graph and iid product-law arguments concern predetermined candidate blocks with score-only acceptance. Current Multi-SpaM's adaptive sampler and downstream gates are not assigned that law. Branch fitting, operation counts, computational counterexamples and code audit are checked/documented material outside Lean refinement. No biological benchmark or finite-sample uncertainty guarantee is reported.
