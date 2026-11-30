# Verification record

Date: 29 November 2026. Status: **source-reviewed, uncompiled draft**.

## Executed

`python3 lean/scripts/sync_challenge_defs.py --check` verifies the byte-identical shared definition block, all 32 exact library/Challenge/Solution theorem headers, the complete Comparator target list, and absence of `sorry`, `admit`, custom `axiom`, or `native_decide` in production proof files and the Solution. The Challenge's 32 intentional holes remain isolated in its independent statement file.

`python3 checks/verify.py` passes with a fixed seed and Python's standard library. Rational arithmetic checks compare recursive pruning against a separate graph representation and complete hidden-state enumeration on three- and four-taxon examples with two and three states, including identity internal edges. It verifies 1,056 pattern probabilities, 32 complete law normalizations, 924 matrix Lipschitz comparisons, 1,300 semigroup-floor entries, 1,584 equal-input comparisons, and 128 actual-representative grid cases. Eighteen confidence calibrations use floating-point logarithms only for the final scalar exponential identity; their mesh inequalities are exact rational comparisons.

`latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex` builds the six-page PDF. The final rendered document is inspected separately. The bibliography uses the corrected JASA venue and DOI for the adaptive-LASSO paper.

The source mathematics and Lean APIs were independently reviewed by the root agent. The review confirmed the main matrix argument, compactness/Borel–Cantelli interface and explicit scope boundary; an unmatched parenthesis, an unused ill-typed intermediate estimate, and missing nonzero denominator hints were corrected. No human line-by-line review has occurred.

## Not executed

- Lean compilation or elaboration;
- the axiom audit in `lean/scripts/Audit.lean`;
- Comparator or NanoDa;
- an external Palomar submission.

These remain real gates. A text/signature audit cannot certify Lean elaboration or the kernel proof. The package contains complete proof source without implementation placeholders, not a claimed machine-verified theorem.

## Matching and background

The [theorem map](theorem-map.md) and metadata enumerate every target. Ordinary labelled-tree probability normalization, CTMC matrix exponential construction, topology counts, BHV properness and finite-tree identifiability are cited classical interfaces. The new concentration proof derives the matrix floor/Lipschitz/finite-net bridge explicitly. The consistency theorem assumes the geometric properties explicitly; it does not postulate the desired convergence.

## Final integration review

The integrating agent reran the independent checks and the 32-target source audit successfully. Metadata validates against the official `formalization.yaml` v0.4 JSON schema, with exactly the Comparator target set. An additional agent independently reviewed the matrix floor, semigroup argument, realizable representatives and finite-net concentration, and the explicit natural-number cardinality bound was made robust before casting. The six-page final PDF was visually inspected. No Lean compilation or kernel verification was performed. The deterministic archive is checked byte for byte against the packaged sources, and the PR is restricted to this question directory.
