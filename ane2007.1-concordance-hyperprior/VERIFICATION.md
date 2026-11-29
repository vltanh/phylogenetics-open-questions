# Verification record

Date: 2026-11-29. Status: source-reviewed, uncompiled Lean draft.

## Completed

- Read the original finite-topology model and concentration-hyperprior question in Ané et al. (2007).
- Distinguished occupied topologies from latent tables; included the finite-base correction explicitly.
- Derived independent two-sided factor bounds and checked the finite summation proof.
- Matched the manuscript's first-appearance definition of the exponent to `MinimumExponent`.
- Checked the actual likelihood-matrix instantiation, including the first topology's base mass and denominator indexing.
- Checked integrability versus positive normalization separately; the zero hyperprior is not mistaken for a posterior.
- Compared used APIs against Mathlib `v4.37.0-rc1` source, including `integrable_const_mul_iff` (an `IsUnit` hypothesis), finite sums, `List.mem_ofFn`, and Gamma-integral signatures.
- `python checks/verify.py`: 6,329 exact finite identities, bound instances, source scans, and smoke checks pass. The count is an implementation check count, not the number of proved theorems.
- `python lean/scripts/sync_challenge_defs.py --check`: exact standalone definition copy and 15 theorem signatures match.
- Proof library and Solution contain no `sorry`, `admit`, `native_decide`, or declared problem-specific axioms.
- Rendered the five-page manuscript with two LaTeX passes, checked for unresolved references and overfull boxes, and visually reviewed all pages.
- Validated submission metadata against the published v0.4 schema and checked the archive and SHA-256 manifests.

## Not performed

- Lean compilation, elaboration, kernel checking or axiom-audit execution.
- Palomar Comparator and NanoDa execution.
- Human peer review or exhaustive novelty certification.
- BUCKy integration, large-data timing or MCMC convergence certification.
- Palomar submission.

The toolchain and dependencies are pinned, an audit source and comparator configuration are included, and Challenge holes are deliberate specifications. Any future compiler/API fixes must preserve the exact finite likelihood matrix, endpoint equivalence, and finite-base table-count formulas.
