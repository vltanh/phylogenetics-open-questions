# Verification record

Reviewed on 2026-11-29.

## Mathematical and source review

- The finite two-leaf law integrates both independent mutation channels over a
  shared hidden uniform ancestor. No expected-value or homology formula is
  assumed. Overlapping count contrasts are the existing weighted active-slot
  observables.
- Arbitrarily separated originals are adjacent precisely when all intervening
  original survivors and insertions are absent. Independent channel probabilities
  give the exact shared-gap polynomial, including deletion-created adjacencies.
- The actual emitted-length variance is derived from finite Bernoulli sums,
  with diagonal and distinct-coordinate second moments treated separately.
- Two-leaf ambiguity is a characterization of indel labelings and correlation
  products. It is not a finite fiber of all six branch parameters and not an
  equality of complete sequence laws.
- Independent agents reviewed the length variance, label equivalence, positive
  factor argument, and all-nine-parameter star identification. The star theorem
  assumes prescribed ancestral length at least two, positive survival and
  correlation, and insertion probability less than one on each branch.
- All seven numbered paper statements are mapped to matching proof declarations.
  The shared Challenge definitions are byte-identical to `Defs.lean`; all 39
  Challenge/Solution target signatures pass the static source audit.

## Exact executable evidence

`checks/verify.py` passes 82 original channel cases, 56,914 weighted emitted-string
outcomes, 33,825 slot/string identities, 1,872 inverse triples, 130 feasible and
2,182 infeasible moment triples, and 12 symmetric-DNA projection cases.

`checks/verify_two_leaf.py` passes 66 two-leaf channel cases through ancestral
length five, 169,752 conditional literal emitted-string records, 768 indel-label
parameter cases (including insertion-one boundaries), and a positive collision
at seven ancestral lengths. It also recovers all nine branch parameters in nine
three-leaf star cases from 74,556 additional conditional emitted-string records.
The star cases include repeated roots, no insertion, perfect survival, and
perfect substitution correlation where the theorem permits them.

All enumeration and inverse comparisons use exact rational arithmetic. Conditional
independence multiplies the two leaf conditional count means, then sums over
every hidden ancestral sign sequence. The closed moment formula is used only
for comparison, never to produce those string expectations.

The floating-point two-leaf prototype was checked on a unique population inverse
and a two-label ambiguous inverse. Its sample residual ranking has no confidence
or finite-sample guarantee.

## Verification boundary

The formal sequence representation is ordered active slots. A separate Lean
`List`/`String` refinement is not formalized. The three-leaf statement compares
three actual two-leaf marginal moment maps, which are the pair marginals of the
independent star model. Four-state DNA projection and prototype statistical
performance are not additional formal theorem claims.

Lean compilation, kernel dependency auditing, Comparator and NanoDa have not
run. Source review and exact executable checks do not substitute for these.
Elaboration errors may remain. The solution library contains no proof admissions
or additional axioms; the independent Challenge intentionally has 39 placeholders.
The official v0.4 metadata schema and all 39 copied declaration signatures pass
the final integration audit. The six-page PDF was rebuilt and every page visually
inspected. The submission archive is rebuilt from these sources and its contents
are compared byte for byte by the packaging script. No human peer review, exhaustive novelty certification,
Palomar submission or acceptance is claimed.
