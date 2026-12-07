# Gaussian tree likelihood without a determinant floor

**Partial answer for `roychoudhury2015.1`.**

This package gives a direct quantitative proof of covariance and mean consistency for approximate global Gaussian likelihood minimizers over any family containing the truth. Candidate covariance matrices may approach singularity or grow without bound: the empirical likelihood itself supplies a barrier. The proof does not use Wald's sufficient conditions.

The [manuscript](docs/paper.pdf) and [Lean library](lean/GaussianBoundary/Main.lean) give the scalar barrier, the Gaussian spectral and mean bounds, the consistency implication, and the Brownian clade-cone results.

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

[RoyChoudhury, Willis and Bunge (2015)](https://doi.org/10.1016/j.jspi.2015.01.001) use the mean vector `κ · 1` and Brownian covariance. Their parameter metric is the sum of BHV distance on internal edges and Euclidean distance on the pendant lengths, root stem and `κ`. The consistency theorem here applies to the Gaussian mean and covariance of every feasible comparison sequence from that model. The clade-cone theorem also gives convergence of the augmented additive distances.

A full answer requires tree-parameter convergence in that product metric and exact likelihood attainment where the estimator is defined as a maximizer. The original domain gives pendant edges strictly positive lengths. The closed cones for the geometric argument include zero pendant lengths. At a true unresolved tree, several resolved cones can contain the same covariance.

[Zwiernik, Uhler and Richards (2017)](https://doi.org/10.1111/rssb.12217) analyze positive-definite linear covariance families and Brownian models with a given topology. The certificate here applies to arbitrary joint families of covariance matrices and mean vectors.

## Package and verification

- [Manuscript source](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Independent Challenge](lean/palomar/GaussianBoundary/Challenge.lean), [Solution](lean/palomar/GaussianBoundary/Solution.lean), [comparator configuration](lean/palomar/GaussianBoundary/comparator.json), and [formalization metadata](lean/palomar/GaussianBoundary/formalization.yaml).
- [Theorem map](docs/theorem-map.md), [literature](docs/literature.md), [scope](docs/selection.md), [verification](docs/verification.md), and [submission notes](docs/submission.md).
- [Independent rational and high-precision checks](checks/verify.py).

Run the checks from this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
```

The library and Solution use the permitted standard Lean axioms. The independent Challenge contains the intentional target placeholders.
