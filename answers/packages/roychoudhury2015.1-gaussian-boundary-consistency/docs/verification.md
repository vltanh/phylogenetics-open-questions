# Verification record

**Question status: Partial — `roychoudhury2015.1`.**

This is a mathematically reviewed, source-reviewed Lean proof draft. It is **uncompiled and not kernel-verified**. No human line-by-line review has been performed. All checks below were completed on 29 November 2026.

## Executed checks

| Check | Result |
| --- | --- |
| `python3 checks/verify.py` | PASS, using exact `Fraction` arithmetic and 80-digit `Decimal` arithmetic |
| Scalar barrier cases | 3,135, including values close to zero and very large values |
| Noncommuting rational matrix identities | 240 cases checking trace, determinant, and covariance reconstruction |
| Rational mean-coordinate inequalities | 600 |
| Full 2×2 spectral comparison certificates | 22 actual candidate/reference comparisons, with characteristic roots evaluated at 80 digits |
| Brownian tree covariance models | 372 models on all rooted binary topologies with 2–5 leaves, including zero edge weights |
| Root-augmented distance pairs | 8,688 exact independent tree-path/covariance comparisons |
| `python3 lean/scripts/sync_challenge_defs.py --check` | PASS: identical definitions; 43 exact library/Challenge/Solution headers; no implementation holes |
| Official formalization v0.4 JSON schema | PASS, using `jsonschema` on the YAML metadata |
| Metadata/comparator target lists | Exactly equal, all 43 targets in the same order |
| PDF build | PASS using `latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex` |
| PDF output | Five pages, 221,514 bytes |
| PDF diagnostics | No overfull boxes or unresolved references |
| PDF visual inspection | All five final pages rendered with Poppler and checked in a contact sheet; final reference page separately inspected |

These finite computations are cross-checks, not proofs of the general theorems. The matrix checks use an SPD rational matrix `W`, set `S=W²`, and compare noncommuting matrices; thus they exercise the actual positive square-root and inverse order, rather than only diagonal special cases. The tree checks separately enumerate paths and covariances, including a root stem.

## Mathematical and source review

An independent agent reviewed the scalar, spectral, reconstruction, mean, consistency, and clade-cone proofs. A second independent review checked the manuscript and mathematical scope. No mathematical defect remained after review. The paper/theorem map/README/submission notes/metadata consistently preserve the Partial label and the original-model gap.

The source review checked these pinned Mathlib APIs, without invoking Lean:

| Source file | APIs used |
| --- | --- |
| `Analysis/SpecialFunctions/Log/Basic.lean` | Positive-domain logarithm inequalities; product and quotient logarithms |
| `Analysis/Real/Sqrt.lean` | Squared square roots; comparison with square roots; scalar continuity |
| `Analysis/Matrix/Spectrum.lean` | Hermitian diagonalization; trace and determinant as sums/products of eigenvalues |
| `Analysis/Matrix/PosDef.lean` | Strict positivity of positive-definite eigenvalues |
| `LinearAlgebra/Matrix/PosDef.lean` | Congruence, inverse positivity, determinant positivity, positive-form Cauchy–Schwarz, rank-one PSD matrices |
| `Analysis/Matrix/Order.lean` | Matrix positive order and positive-square-root interfaces |
| `Analysis/Matrix/HermitianFunctionalCalculus.lean` | The unscoped Hermitian matrix functional-calculus instance |
| `Analysis/CStarAlgebra/Matrix.lean` | Unitary entry bounds and `Matrix.Norms.L2Operator` instances |
| `Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Basic.lean` | Square-root square and invertibility |
| `Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Isometric.lean` | Continuity of square root on the positive cone |
| `LinearAlgebra/Matrix/NonsingularInverse.lean` | Determinant inverse, inverse product order, double inverse, cancellation |
| `Topology/Instances/Matrix.lean` | Continuity of trace, determinant, matrix/vector products, and inverse |
| `Topology/Sequences.lean` | Compact subsequence extraction and sequential closedness |
| `Topology/Order/LiminfLimsup.lean` | Upper bounded range of a convergent real sequence |
| `Order/ConditionallyCompleteLattice/Basic.lean` | Approximate values above a finite infimum |

Review corrections included explicitly supplying the L2 operator-norm scope for square-root continuity, typing intermediate limit expressions, and using explicit multiplication/squaring order lemmas in place of unnecessary nonlinear tactic steps. The precise effect of all tactics and instance inference remains untested until compilation.

## Paper/formal scope

The source proves actual Gaussian matrix identities and the statistical consistency implication. It does not assume the candidate estimates stay in a compact set or assume the desired convergence. Empirical first/second moment convergence is an explicit input. For iid Gaussian data, the strong law and eventual SPD are background; the manuscript gives the exact pathwise finite-tail reindexing needed for the formal all-index SPD interface.

Approximate minima exist without an exact-attainment claim. The topology theorem assumes that the true covariance belongs to no wrong closed cone; unresolved zero-edge cases do not automatically satisfy that condition. Root-augmented distance identities and convergence are proved, while classical graph reconstruction is cited background. The original source's `κ`, complete model, equivalence relation, and tree metric have not been matched, which is why the catalogue status remains Partial.

Zwiernik–Uhler–Richards is credited for prior unrestricted Gaussian covariance and known-tree Brownian likelihood work. No novelty claim is made for generic Gaussian likelihood geometry or the generic MLE consistency principle.

## Not executed

Lean, Lake, compilation, kernel checking, the prepared axiom audit, Comparator, and NanoDa were not run. Their configuration files are submission inputs, not evidence that validation succeeded. Only the Challenge contains intentional placeholders; the proof library and Solution have none. The permitted standard axioms are configured, but their actual dependency closure has not been kernel-audited.
