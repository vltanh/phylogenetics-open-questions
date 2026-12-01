# A global nonnegative OLS phylogeny theorem

**Question:** cavallisforza1967.12 (1967). The pinned Lean build and local axiom audits passed for all nine targets.

For every metric on n≥3 taxa, exhaustive topology search rejecting negative unconstrained OLS edge lengths attains the global nonnegative least-squares optimum. Every global optimum of the relaxation that allows signed pendant lengths has this property on every binary refinement after zero internal edges are contracted. Factorable positive weights also work. For nonmetric dissimilarities there are counterexamples for every n≥3; the signed global optimum may be strictly better even on a strict metric.

- [Manuscript](docs/paper.md): complete mathematical proof, distinctions and prior work.
- [Prior work audit](PRIOR_WORK.md).
- [Lean algebra and finite-matrix refinement model](lean/NonnegativeOLS/Main.lean).
- [Palomar Challenge](lean/palomar/NonnegativeOLS/Challenge.lean), [Solution](lean/palomar/NonnegativeOLS/Solution.lean), comparator and metadata.
- [Independent exact checks](checks/verify.py).

The manuscript proves the same metric OLS result as #492. The formal supplement packages its finite-matrix consequence in `global_rejection_exact`. Given attainment and refinement certificates, it produces a nonnegative coefficient vector that is globally optimal under the relaxed constraints and optimal on its topology against arbitrary signed coefficients. The manuscript supplies those certificates for actual phylogenetic trees. [Canonical residual-block package](../cavallisforza1967.12-nonnegative-ols/README.md).

Run `python3 checks/verify.py` for the exact examples. In `lean/`, run `lake exe cache get` and `lake build`. The Palomar metadata validates against schema v0.4. Comparator and NanoDa validation remain pending.
