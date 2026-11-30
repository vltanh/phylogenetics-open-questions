# Verification record

## Completed

- Mathematical derivation of the finite score envelope, weighted strictness,
  common-core mixture and four-stem estimate.
- Actual MSC interpretation checked against the source's independence condition;
  all constructed edges are finite and positive and the tree may be ultrametric.
- Exact independent calculations in `checks/verify.py`:
  201 telescoping moment products; 52 nonnegative normalized Kingman transition
  rows and absorption bounds; 432 mixture-score checks; six actual eight-taxon
  MSC joint laws and 54 score/weight checks.
- Full actual-MSC laws computed from labelled lineage partitions, with no
  common-core covariance assumption. Both marginals equal the chosen core CF
  exactly, and positive finite examples satisfy strict upper bounds.
- 34 independent Challenge/Solution interfaces and copied definitions generated
  from the canonical proof source and checked byte-for-byte.
- All Lean files use module headers; the Challenge is below 1,000 lines and
  100 KiB. Proof admissions occur only in the intentional Challenge.
- Formalization metadata validates against the official Palomar v0.4 schema.
- The reference dependency lock is included with the project name updated;
  Mathlib's revision and input revision both equal the pinned SHA, and the
  toolchain agrees with Lean v4.37.0-rc1.
- The five-page paper builds successfully with pdfLaTeX. All five rendered
  pages were visually inspected; there are no clipped formulas or overfull boxes.

## Not performed

Lean compilation, elaboration and kernel replay; runtime axiom inspection;
Comparator and NanoDa; external Palomar submission; expert novelty review.

## Formal boundary

The paper's numbered finite statements match the Lean definitions and theorem
statements. Section 3 is an explicitly separate actual-MSC application. The
continuous-time process, exponential moment integration, sampling consistency,
strong-Markov independence, positive support of all gene trees, and supremum
argument over actual MSC trees are not kernel-formalized. This is partial
formal coverage, not a complete formally verified MSC extremal theorem.

The Python program is a reference computation, not extracted verified code.
