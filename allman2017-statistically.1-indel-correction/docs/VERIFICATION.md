# Verification record

Reviewed on 2026-11-29.

- Independent mathematical review confirmed the conditional cancellation,
  adjacency criterion, exact finite-channel moments, inverse, and complete
  feasible region, including insertion probability one.
- The proof source uses an explicit finite product law. Its sequence
  representation is ordered active slots. Refinement to an emitted Lean
  `List`/`String` is not formalized; Python independently checks ordinary counts
  in emitted strings against the slot representation.
- Exact rational enumeration passed for 82 channel parameter cases, 56,914
  weighted emitted-string outcomes, 33,825 slot/string identities, 1,872 inverse
  parameter triples, and 130 feasible plus 2,182 infeasible moment triples.
- Independent static audit checked all 18 Challenge/Solution target signatures,
  copied definitions, Mathlib-only Challenge imports, and the absence of proof
  admissions and new axioms outside the intentionally incomplete Challenge.
- Metadata validates against the official v0.4 schema from
  `mathlib-initiative/formalization.yaml`.
- The final five-page paper was rebuilt and every page visually inspected.

The conditional general-history statement explicitly preserves independence of
the history from ancestral letters, mutation multipliers, and inserted letters.
The stated Bernoulli channel satisfies that condition. The paper records the
ancestor–descendant, population-moment, and uniform-random-ancestor restrictions.

Lean compilation, kernel axiom auditing, Comparator, and NanoDa were not run.
These are reviewed proof drafts; elaboration errors may remain. No Palomar
submission, acceptance, human peer review, or exhaustive novelty certification
is claimed.
