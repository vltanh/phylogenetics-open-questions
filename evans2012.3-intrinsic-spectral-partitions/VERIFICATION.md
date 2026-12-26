# Verification boundary

Status: **Partial** original question; **Claimed** scoped mathematics. Sources manually reviewed; **Lean uncompiled**.

## Completed

- Compared the source covariance formula and source question with the finite model in the paper.
- Checked the rank-two proof algebraically, including nodal-free witnesses and the perpendicular-vector exception.
- Checked the star's strictly positive read probabilities, normalization, centering factor, covariance factor `1/256`, orthonormal eigenfunctions, simple positive eigenvalues, and products.
- Verified 2,304 exact integer-vector pairs; the 1,920 unstable pairs return two exact rational frames with different coassignments.
- Verified ten positive star read datasets, complete positive spectral reconstruction, tie-cutoff rejection, and covariance construction on an additional non-star tree with internal/root atoms.
- Checked copied Challenge definitions, all 46 library/Challenge/Solution signatures, comparator target completeness, proof-source admission scans, and full audit import coverage.
- Built the manuscript, rendered it, and visually inspected all six pages.
- Independent agents reviewed the source realization, simple-spectrum perturbations, rank-two signs, and formal scope; the normalization bridge and comparator definition checks incorporate that review.

## Not run

Lean elaboration, compilation, kernel checks, actual axiom-dependency traversal, Comparator, and NanoDa. No Palomar submission, acceptance, human review, or journal peer review has occurred. Source scans and exact Python checks are not substitutes for these checks.

The proof-library and Solution sources have no `sorry`, `admit`, custom axiom declaration, or imported Challenge theorem. The Challenge intentionally contains its 46 statement holes. The advertised standard axioms are the allowed set, not an executed dependency report.

## Fidelity and implementation limits

Every numbered paper theorem has actual proof sources listed in the paper's correspondence table. The formal mathematical domain is finite cells with literal covariance arrays, exactly as stated in the paper. The source's probability measures are instantiated by strictly positive finite tip distributions, whose probabilities are proved directly. No Gaussian limit is assumed or claimed.

The prototype independently computes rational certificates. It is not extracted Lean, and it accepts a supplied rational positive eigensystem which it verifies by orthonormality and reconstruction. It does not compute arbitrary exact irrational spectra. Threshold stability is proved for each edge predicate; equal predicates give the same threshold graph, so the ordinary deterministic component operation has the same result.
