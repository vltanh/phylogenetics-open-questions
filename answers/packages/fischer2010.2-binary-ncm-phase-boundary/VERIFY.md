# Verification record

Date: 29 November 2026.

## Completed

- Primary source model and original question checked in the Fischer–Thatte author manuscript.
- Independent mathematical/source reviews by the stochastic and combinatorial agents: actual Markov pruning, conditional parsimony, all region closures, normalization, constructive lower witness, site and alignment maxima, and the optimizer equivalence.
- Separate review of the square-root threshold identity.
- Source corrections include dependent induction, explicit state swaps, finite-product monotonicity at the pinned Mathlib revision, and exact minimum-witness rewriting.
- Thirteen identical proof-module/Challenge/Solution theorem signatures; independent Challenge imports only Mathlib; copied definitions match verbatim.
- No `sorry`, `admit`, new `axiom`, or `native_decide` in the proof library or Solution. The thirteen designated Challenge targets contain the expected placeholders.
- Official v0.4 formalization metadata schema validated.
- Independent exact-rational checks: 43,152 corner messages, 816 site maxima, 500 larger interior-parameter and attaining-witness cases. See `checks/results.json`.
- Five-page PDF rendered from `docs/paper.tex`, with zero final LaTeX warnings; every page visually inspected.

## Not performed

Lean compilation/elaboration, kernel verification, axiom auditing, Palomar Comparator and NanoDa execution, independent human mathematical review, and external submission. No statement in this package claims those outcomes.

## Delimited remainder

The source theorem covers binary topologies of arbitrary size. The original question also allows multifurcations. A constructive parsimony-preserving zero-edge refinement argument has been established mathematically but is not included as a formal theorem; the genuine arbitrary-degree datatype and transport proof remain to be written. The catalogue therefore remains `partial` for this question.
