# Gaussian tree likelihood without a determinant floor

**Question status: Partial — `roychoudhury2015.1`.**

This package gives a direct quantitative proof of covariance and mean consistency for approximate global Gaussian likelihood minimizers over any family containing the truth. Candidate covariance matrices may approach singularity or grow without bound: the empirical likelihood itself supplies a barrier. The proof does not use Wald's sufficient conditions.

The [paper](docs/paper.pdf) and [complete Lean proof source](lean/GaussianBoundary/Main.lean) cover the same numbered results. The Lean draft has been reviewed against the pinned Mathlib source and independently reviewed by another agent. **It has not been compiled or kernel-verified.** No person has reviewed it line by line.

## Result

For positive-definite empirical covariance `S`, empirical mean `m`, candidate covariance `C`, and candidate mean `u`, write

\[
J(C,u)=\log\det C+\operatorname{tr}(SC^{-1})+(m-u)^TC^{-1}(m-u).
\]

A comparison `J(C,u) ≤ J(C₀,u₀)+η` supplies the observable excess

\[
d=J(C_0,u_0)-(\log\det S+p)+\eta.
\]

Every eigenvalue `λ` of `S^(1/2) C^(-1) S^(1/2)` then satisfies

\[
|\lambda-1|\le\sqrt d(2+\sqrt d),\qquad
e^{-d-1}\le\lambda\le2(d+\log2).
\]

The same comparison controls the mean error. When the empirical moments approach the true moments and the optimization tolerance tends to zero, the fitted covariance and mean converge to their true values. Arbitrarily accurate global approximate minima exist in every nonempty feasible Gaussian family. Exact MLEs satisfy the consistency comparison whenever they exist.

The tree specialization verifies the standard Brownian formula `C = ∑ₑ wₑ cₑcₑᵀ`, positivity, closedness of each nonnegative clade cone, closedness of finite unions, and the useful bound `wₑ ≤ trace(C)` for every nonempty clade. It also proves convergence of root-augmented tree distances and eventual topology recovery under an explicit exclusion of the true covariance from every wrong closed cone.

| Paper result | Formal scope |
| --- | --- |
| Lemma 1 | Scalar logarithmic barrier and quantitative eigenvalue bounds |
| Lemma 2 | Actual matrix spectral decomposition and existence of approximate minima |
| Theorem 3 | Observable spectral, entrywise, and mean certificates; covariance reconstruction |
| Theorem 4 | Covariance/mean convergence from empirical moments, with an almost-sure wrapper |
| Theorem 5 | Concrete clade-cone geometry, root-distance identities, topology exclusion |

## Why Partial

The original question asks for the full tree-estimator conclusion of [RoyChoudhury, Willis and Bunge (2015)](https://doi.org/10.1016/j.jspi.2015.01.001). Its publisher preview confirms the Gaussian Brownian model and determinant restriction, but the complete article was unavailable during this work. The meaning of its parameter `κ` and its precise tree metric have not been verified. We therefore do not equate the model above with every parameter of that article.

To close the catalogue row, obtain the complete original model, match its nuisance parameters and metric, and discharge the corresponding tree-identification/continuity interface. Exact likelihood attainment also needs checking if the original formulation requires it. Zero-length internal edges can make a resolved topology nonidentifiable; covariance and contracted-distance consistency still apply.

The standard Gaussian geometry is credited to the existing literature. [Zwiernik, Uhler and Richards (2017)](https://doi.org/10.1111/rssb.12217) already study unrestricted positive-definite fixed linear covariance families and Brownian models with known tree structure. We claim a quantitative bridge and matching formal draft toward the catalogue question, not discovery of generic Gaussian MLE consistency.

## Package and verification

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

- [Manuscript source](docs/paper.tex) and [PDF](docs/paper.pdf).
- [43-target independent Challenge](lean/palomar/GaussianBoundary/Challenge.lean), [Solution](lean/palomar/GaussianBoundary/Solution.lean), [comparator configuration](lean/palomar/GaussianBoundary/comparator.json), and [formalization metadata](lean/palomar/GaussianBoundary/formalization.yaml).
- [Exact theorem map](docs/theorem-map.md), [literature and source limitations](docs/literature.md), [selection record](docs/selection.md), [verification record](docs/verification.md), and [submission notes](docs/submission.md).
- [Independent rational and high-precision checks](checks/verify.py).

Run the non-Lean checks from this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The Lean library and Solution contain no `sorry`, `admit`, custom axioms, or `native_decide`. Only the independent Challenge contains its 43 intentional target placeholders. The toolchain and Mathlib revision are pinned. Lean, Lake, Comparator, NanoDa, and the axiom audit were not executed.
