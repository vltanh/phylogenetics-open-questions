# Verification record

Status: source-reviewed mathematical and Lean draft; **no Lean compilation**.

## Mathematical review

The paper's ten numbered results correspond to twenty exported Lean targets. A separate agent reviewed the generic matrix certificate, normalization, trace identities, inverse-basis attainment, and scope of the Brownian interpretation. The proof uses actual finite real matrices and positive eigenvalues. No formal hypothesis assumes the desired global optimality conclusion.

The paper's biological application depends on published contrast rerooting and the inclusion of Brownian precisions in the grounded Laplacian cone. The graph-incidence path identity is an explicit, checkable premise of the matrix path interface; this draft does not claim that the entire graph theory or Gaussian density has been mechanized.

## Static Lean review

The dependency revision is Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, toolchain `leanprover/lean4:v4.37.0-rc1`, matching the reference layout. Relevant theorem names and argument orders were checked against that Mathlib source, including eigenvalue positivity, determinant and trace spectral identities, conjugation positivity, matrix trace cycles, diagonal determinants, and real logarithm identities.

`lean/scripts/check_interfaces.py` verifies that every Comparator target has exactly the same signature in the independent Challenge, Solution, and corresponding proof-library declaration. It checks the copied definitions, Challenge imports, twenty intentional Challenge admissions, absence of admissions/new axiom declarations in the proof library and Solution, and completeness of the target map. `sync_challenge_defs.py --check` separately checks the shared definitions.

These are source-level checks. Lean elaboration, kernel checking, `#print axioms`, Comparator, and NanoDa have **not** run. The source scan is not a computed axiom audit; type elaboration corrections may still be needed.

## Executable checks

`python3 checks/verify.py` passed:

| Check | Cases |
| --- | ---: |
| Exact branching/latent/packing examples | 3 |
| Reference-taxon invariance | 12 |
| Common-character-shift invariance | 3 |
| Exhaustive observed labelled tree comparison, four taxa on two datasets | 32 |
| Independently sampled positive latent-tree competitors, direct Gaussian score | 120 |
| Invalid or unsupported inputs rejected | 4 |

The checker verifies rational matrix inversion identities, precision-cone reconstruction, trace cost, normalized ratio, and path-packing feasibility. Only objective comparison diagnostics and printed logarithms use floating arithmetic. Tests are finite evidence for the implementation, not a substitute for the proof or a verified refinement of Lean.

## Document and package checks

The seven-page PDF was built with `latexmk`, rasterized with `pdftoppm`, and all pages visually reviewed. The final paper has no unresolved references or overfull boxes. The package includes the source, PDF, independent target files, comparator, metadata, pinned manifest, audit commands, exact examples, and the selection/source audits. Preparing this bundle does not submit it to Palomar.
