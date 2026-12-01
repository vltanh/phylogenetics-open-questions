# Partial: global certificates for Brownian contrast likelihood

**Question:** [`felsenstein1973.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), Maximum likelihood, 1973.

**Status: Partial.** This package gives a practical global upper bound and an exactness test for any supplied Brownian tree. It does not settle unrestricted global topology search.

For a candidate contrast precision `K0`, empirical contrast covariance `S`, `m` independent characters, and `d = N − 1`, compute

\[
c=\operatorname{tr}(SK_0),\qquad
\rho=\max_{i<j}\frac{R_{ij}}{D_{ij}},\qquad
\eta=\frac{c\rho}{d}.
\]

Here `Rij` is the candidate tree's pair variance and `Dij` is the empirical mean-square pair difference. Multiply every candidate branch variance by `c/d`. The rescaled candidate is optimal along its scale ray, and its remaining log-likelihood gap against **all latent Brownian trees** is at most

\[
\frac{md}{2}\log\eta.
\]

The rational checker verifies `eta ≥ 1`; `eta = 1` certifies global optimality. An observed-taxon minimum spanning tree supplies a default candidate. A feasible positive path packing can tighten its bound.

## Scope and prior answers

The objective is **Brownian contrast likelihood / REML**, with independent characters or known character-covariance whitening. The package does not optimize an unknown covariance between characters. Candidate and competing trees may have nonnegative branch variances, provided their observed contrast covariance is positive definite. The data must have strictly positive empirical pair differences. A failed exactness certificate does not prove that a tree is suboptimal: the upper bound uses a larger precision cone that also contains cyclic graphs.

The **one-sample case is already answered in the literature**: [Truell et al.](https://arxiv.org/abs/2112.00816) provide exact fixed-tree and all-topology results. The tree-Laplacian MST estimator and effective-resistance optimality conditions are also known; see [Lu, Pavez and Ortega (2018)](https://doi.org/10.1109/DSW.2018.8439909) and [Pavez (2022)](https://proceedings.mlr.press/v151/pavez22a.html). This draft specializes standard log-determinant duality into a normalized quantitative certificate and usable checker, and makes no novelty claim for those foundations.

Repository and literature checks are recorded in [selection-audit.md](selection-audit.md) and [docs/source-audit.md](docs/source-audit.md). No prior repository attempt at this exact question was located in the inspected main history, 286 all-state PRs, or 311 remote branch names.

## Contents

- [Draft paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex): complete mathematical argument, prior work, examples, limitations, and theorem-to-Lean map.
- [Exact rational checker](checks/certificate.py): accepts data and an optional latent tree; otherwise constructs an MST. Python standard library only.
- [Lean proof library](lean/BrownianCertificates/Main.lean): spectral log-determinant proof, factor and gap bounds, optimal scale, inverse-basis attainment, objective identity, path interface, and elementary data lemmas.
- [Palomar Challenge](lean/palomar/BrownianCertificates/Challenge.lean), [Solution](lean/palomar/BrownianCertificates/Solution.lean), [comparator](lean/palomar/BrownianCertificates/comparator.json), and [metadata](lean/palomar/BrownianCertificates/formalization.yaml).
- [Verification record](docs/verification.md) and [submission instructions](submission/README.md).

## Run the certifier

From this directory:

```sh
python3 checks/certificate.py checks/example_branching.json
python3 checks/certificate.py checks/example_latent.json --root 2
python3 checks/certificate.py checks/example_packing.json --packing-sweeps 2
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 lean/scripts/check_interfaces.py
```

Input is JSON with `data` as a taxa-by-character array. Integers, decimal numbers, and strings such as `"1/3"` are interpreted as exact rational values. Optional `tree` entries are `[node_u, node_v, variance]`; observed nodes are `0,...,N-1`, and larger integer labels identify latent vertices. Edge variances must be nonnegative and the observed contrast covariance must be positive definite. Example:

```json
{
  "data": [[0, 0], [1, 0], [-1, 2], [-1, -2]],
  "tree": [[0, 4, "1/4"], [1, 4, "1/2"], [4, 5, "1/3"], [2, 5, 2], [3, 5, 2]]
}
```

The branching default example certifies an exact global optimum. The supplied latent-tree example has `c = 88/27`, `rho = 3/2`, and `eta = 44/27`: its log-likelihood gap after rescaling is at most `3 log(44/27) ≈ 1.4651`. The packing example improves the scalar bound `3 log(9/5) ≈ 1.7634` to `log(81/25) ≈ 1.1756`. The coordinate packing routine returns a feasible packing; it does not claim to solve the packing optimization.

Rational arithmetic controls every acceptance decision. Exact bounds are printed as logarithms of rationals. Decimal logarithms are informational, not interval-certified enclosures.

## Verification status

**The Lean code is a source-reviewed draft and has not been compiled.** The paper and all 20 Challenge/Solution target signatures have been compared; the proof library and Solution have no admissions or new axiom declarations in a source scan. This is not a claim of Lean kernel verification. Elaboration corrections may remain. The Challenge has precisely 20 intentional target admissions.

The substantial generic matrix bound is proved from positive eigenvalues and `log t ≤ t − 1`; global optimality is not assumed as a hypothesis. The Brownian-model inclusion in the precision cone, graph-incidence identities, and Gaussian probability interpretation are cited mathematical background rather than mechanized parts of this draft. The Python program is not a verified refinement of Lean.

Finite implementation checks passed: three exact examples, twelve reference-taxon choices, three common shifts, all sixteen observed labelled trees on four taxa for each of two datasets, 120 sampled latent-tree competitors, and four rejected invalid inputs. These checks support the implementation and do not replace a general proof.

To perform the later kernel and axiom checks:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The toolchain and Mathlib commit match the reference layout. Comparator/NanoDa and external Palomar submission have not been run. The prepared archive contains the sources and manifest needed for those steps.
