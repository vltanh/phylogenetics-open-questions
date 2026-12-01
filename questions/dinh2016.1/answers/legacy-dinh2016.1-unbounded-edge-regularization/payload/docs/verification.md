# Verification record

The pinned Lean build and compiled axiom audit passed for all 33 configured
targets. The mathematical scope is the removal of the known upper branch
bound under the original fixed-model and positive pendant-floor assumptions.

## Executed

`python3 lean/scripts/sync_challenge_defs.py --check` verifies the byte-identical shared definition block, all 33 exact library/Challenge/Solution theorem headers, the complete Comparator target list, and absence of `sorry`, `admit`, custom `axiom`, or `native_decide` in production proof files and the Solution. The Challenge's 33 intentional holes remain isolated in its independent statement file.

`python3 checks/verify.py` passes with a fixed seed and Python's standard library. Rational arithmetic checks compare recursive pruning against a separate graph representation and complete hidden-state enumeration on three- and four-taxon examples with two and three states, including identity internal edges. It verifies 1,056 pattern probabilities, 32 complete law normalizations, 924 matrix Lipschitz comparisons, 1,300 semigroup-floor entries, 1,584 equal-input comparisons, and 128 actual-representative grid cases. Eighteen confidence calibrations use floating-point logarithms only for the final scalar exponential identity; their mesh inequalities are exact rational comparisons.

`latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex` builds the PDF. The final rendered document is inspected separately. The bibliography uses the corrected JASA venue and DOI for the adaptive-LASSO paper.

The source mathematics and Lean APIs were independently reviewed by the root agent. The review confirmed the main matrix argument, compactness/Borel–Cantelli interface and explicit scope boundary; an unmatched parenthesis, an unused ill-typed intermediate estimate, and missing nonzero denominator hints were corrected. No human line-by-line review has occurred.

## Compiled proof checks

`lake build UnboundedEdges Palomar` passed with Lean 4.37.0-rc1 and Mathlib
commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The 33 compiled targets
use only `propext`, `Quot.sound` and `Classical.choice`. Sandboxed Comparator
replayed all 33 separate Challenge and Solution targets with the default Lean
kernel. The bundled configuration also enables NanoDa. Lean's reserved
lambda token was replaced with an ordinary binder for the penalty weight.
The remaining repairs handle scoped notation, finite-net inequalities,
finite pruning sums, and the compact-sublevel comparison.
The definitions and theorem statements retain their original mathematical scope.

## Matching and background

The [theorem map](theorem-map.md) and metadata enumerate every target. Ordinary labelled-tree probability normalization, CTMC matrix exponential construction, topology counts, BHV properness and finite-tree identifiability are cited classical interfaces. The new concentration proof derives the matrix floor/Lipschitz/finite-net bridge explicitly. The consistency theorem assumes the geometric properties explicitly; it does not postulate the desired convergence.

## Previous integration review

The integrating agent reran the independent checks and the 32-target source audit successfully. Metadata validates against the official `formalization.yaml` v0.4 JSON schema, with exactly the Comparator target set. An additional agent independently reviewed the matrix floor, semigroup argument, realizable representatives and finite-net concentration, and the explicit natural-number cardinality bound was made robust before casting. The six-page final PDF was visually inspected. That review used source-level checks. The deterministic archive is checked byte for byte against the packaged sources, and the PR is restricted to this question directory.

## Continuation review

The original Section 8 asks for precisely the unbounded-edge uniform bound
and regularizer constraints supplied here, so the question is marked
**Claimed**. The retained positive pendant floor is part of the original
setting. An added source proof, `observed_coordinate_cap`, converts the
observed objective at any feasible reference into a cap on every coordinate
controlled by the radial penalty. In the BHV application, the split-coordinate
inequality is cited from Section 2.2 of the original paper. This also makes
explicit that the guide need not satisfy the pendant constraint.

The new proof is a direct consequence of `observed_localization`,
`Real.le_sqrt_of_sq_le`, and the stated coordinate bound. No additional
probabilistic or geometric conclusion is assumed. The separate adaptive-rate
programme remains outside this question's claim.

The 33-target source audit and the full independent computational checks
were rerun successfully. The updated metadata passed the official v0.4
schema and matches the Comparator target list exactly. The revised six-page
PDF was rebuilt twice through `latexmk`, rendered with Poppler, and all six
pages were visually inspected. No unresolved references or overfull boxes
were reported. The new coordinate formula and the Claimed status are visible
in the rendered manuscript. The compiled checks above were performed in the subsequent repository integration review.
