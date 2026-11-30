# Checkpoint — Partial

## Completed

1. Exact weighted homogeneity of the concrete TKF91 one-state word recurrence.
2. A physical scaling curve and its exact full-likelihood change.
3. For arbitrary input lengths, every nonzero-likelihood interior local maximum
   with a free interior substitution-mixture coordinate has
   `rho=(|x|+|y|)/(|x|+|y|+2)`.
4. Exact positive-lineage marginal for one residue against any positive length.
5. A strict conditional score identity at the source's plug-in ratio, including
   pooled empirical composition and a rational finite-time example.

## Why this is Partial

The source asks about all shortcuts in the TKF92 procedure. Our all-length theorem
covers its TKF91 (`r=0`) boundary and an adjustable substitution-mixture coordinate.
It does not solve positive fragment continuation, base-frequency fitting, global
boundary selection, estimator bias or corrected uncertainty estimates.

## Rejected or parked routes

- The stationary one-sequence length law reduces to a constrained hurdle-geometric
  model. Its elementary MLE/ascertainment properties are not a response to the
  actual related-sequence optimization and were not packaged as a new result.
- Conditional nonstationarity initially looked like a general full-ML obstruction.
  Allowing the substitution-mixture coordinate to move reveals the exact positive
  scaling theorem. The conditional result is retained with its proper scope.
- A numerical search of small two-row examples suggested tiny ratio discrepancies
  on substitution boundaries. Those numerical optima are not used as proof.
- `thorne1991.2` and `allison1994.3` were excluded because prior repository PRs already
  address them. `thorne1991.5` was screened in earlier repository notes, so also
  excluded. Broad old model-extension requests often have extensive later solutions.

## Next meaningful target

Derive or refute an exact profile equation for positive TKF92 fragment continuation,
following the original authors' likelihood rather than a generic independent length
model. Analyze substitution boundary faces separately before claiming global exact
profiling. Composition plug-in optimality needs an independent argument.
