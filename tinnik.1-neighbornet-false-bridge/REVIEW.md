# Independent review record

The authoring agent developed the witness and package. The parent agent independently reviewed the result before publication. This is **agent review**, not human peer review or kernel certification.

## Independent mathematical checks

- Rebuilt the entire four-lineage whole-edge experiment from the literal directed graph, without importing the authoring implementation.
- Obtained exactly the 15 stated rational concordance-factor vectors.
- Enumerated the eight parent switchings and verified that every absent quartet has strictly smaller probability than every displayed quartet.
- Confirmed the smallest B-row minimum gap is `33/2048`.
- Reconstructed the categorical NANUQ matrix and checked the network's only internal bridge is `ab | cdef`.
- Independently rebuilt the circular split design matrix for raw order `(f,d,e,c,a,b)`, found determinant `1024`, solved the exact rational active normal equations, and checked every KKT inequality. The squared residual is `9` and the false `ce` weight is `1/4`.
- Audited the recurrence against the full 2007 primary source: cluster averages, cluster Q, endpoint R/Q, effective cluster count, equal-parameter reductions and expansion match.
- Rechecked the ordering transcript, including the canonical rotation `(a,b,f,d,e,c)`.

The raw-order certificate and the package's canonical-order certificate differ only by the induced permutation of split columns. The complete canonical certificate is in `checks/projection.json`.

A second independent agent reviewed all six Lean modules and the manuscript read-only. It confirmed that ascending lineage-group order is preserved for `pairClass`, that the ordering targets verify actual minimizations and transitions, and that optimality and uniqueness are over the real field. It found no mathematical-definition mismatch or obvious source blocker. It also confirmed that the main finite conjunction is deliberately narrower than the documented biological and splits-graph interpretations. No compilation was performed.

## Corrections made during review

- Restricted the headline result to the stated 2007 recurrence and canonical lexicographic convention after the exact tie search found two successful orders.
- Corrected the canonical order to the actual rotation of the output.
- Added explicit `BigOperators` scopes to Lean sources.
- Sorted endpoint candidates by numerical pair before minimizing, so the generic tie convention matches the Python implementation, not merely this instance.
- Included the complete inactive-gradient condition, a real sum-of-squares identity and a literal left inverse; no optimum claim rests on numerical solver output.
- Separated the original categorical CF distance from the generalized displayed-quartet metric in the level-2 literature.
- Conditioned the asymptotic statement on consistent quartet classification, rather than assuming fixed-significance tests select every true null with probability tending to one.

## Limits of review

Lean was not compiled. Finite `decide` targets and tactic scripts have been checked at the source level, and their underlying arithmetic/graph claims were independently verified. The exact statement correspondence is audited mechanically as source text. The continuous-process interpretation, standard split-graph theorem and analytic consequences are documented in `COVERAGE.md`.
