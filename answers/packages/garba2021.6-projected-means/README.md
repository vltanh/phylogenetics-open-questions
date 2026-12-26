# Nonunique projected means from two resolved quartet trees

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The formal sample theorem assumes CompatibleScore. Instantiation via the SPD spectral formula and existence by closedness and properness are geometric arguments in the paper. Nonuniqueness concerns the projection back to wald space. It is compatible with uniqueness of the ambient affine-invariant barycenter.

**Question:** `garba2021.6`. properties of the mean obtained by projecting the unique ambient covariance Fréchet mean into Wald space.

**Partial result.** General projection-set structure and global algorithms remain open.

## Result

For **every `0 < b < a < 1`**, take the two quartet covariance matrices

```text
C1 = [[1,a,b,b], [a,1,b,b], [b,b,1,a], [b,b,a,1]]
C2 = [[1,b,a,b], [b,1,b,a], [a,b,1,b], [b,a,b,1]]
```

They are genuine fully resolved trees: all four pendant edge correlations are `sqrt(a)` and the internal edge correlation is `b/a`. All edge lengths are positive and finite.

Their unique affine-invariant ambient barycenter has **at least two globally closest Wald forests**. Every closest forest has a distinct, equally close relabelled forest. Consequently a single-valued projected-mean rule cannot preserve every taxon permutation on this family.

The proof covers the whole parameter family. It does not infer global minima from a numerical optimizer. It uses sample symmetries to constrain a hypothetical unique minimizer, excludes the opposite quartet branch by a strict spectral rearrangement, and excludes the remaining star by a negative resolving derivative.

Padding both observations with the same independent forest extends nonuniqueness to **every number of taxa `n ≥ 4`**. This extension uses forests for `n > 4`; the explicit four-taxon observations are connected and fully resolved. Neither nonunique intrinsic Wald means nor nonunique intrinsic Wald geodesics follows from this result.

## Prior work and novelty

Garba et al. already warned that an **arbitrary covariance target** can have nonunique closest points (§5.1, Figure 8 of [the 2021 paper](https://doi.org/10.1007/s00285-021-01553-x)). Garba's [2019 thesis](https://theses.ncl.ac.uk/jspui/handle/10443/4783), §6.4.3, already investigates projected ambient means numerically. [Lueg et al. 2024](https://doi.org/10.1112/jlms.12893) give the Wald representation and closedness used here.

The contribution is an explicit **two-parameter family of barycenters of actual resolved tree samples**, with a global nonuniqueness proof and a symmetry obstruction. We do not claim the first observation of nonunique arbitrary-target projection. See [LITERATURE.md](LITERATURE.md) for the repository and literature audit.

## Paper and formal scope

- [Paper](docs/paper.pdf) · [LaTeX source](docs/paper.tex).
- [Lean definitions](lean/ProjectedMeans/Defs.lean) · [Main module](lean/ProjectedMeans/Main.lean).
- [Independent Palomar targets](lean/palomar/ProjectedMeans/Challenge.lean) · [Solutions](lean/palomar/ProjectedMeans/Solution.lean).
- [Prepared submission archive](submission.zip) · [SHA-256](submission.sha256).
- [Statement alignment](checks/alignment.json) · [review record](checks/REVIEW.md) · [submission instructions](SUBMISSION.md).

The main Lean theorem states exactly the paper's score-level theorem: `CompatibleScore` supplies permutation invariance and the commuting affine-invariant spectral formula. The ordinary proof derives the obstruction; it assumes no minimum, nonuniqueness, descent or desired conclusion. Every existing minimizer receives a distinct partner, and uniqueness is impossible. The explicit quartet covariance inequalities, relabellings, positive-edge family, Hadamard diagonalization and derivative calculations are included.

The paper separately instantiates this interface using the standard SPD distance/midpoint formulas and the published forest representation. Closedness and properness supply existence of a projection; Gaussian marginal contraction supplies the all-taxon lifting application. This package does **not** claim that those broad geometric inputs have been redeveloped in Lean. The formal statements retain their interfaces explicitly, and the paper-to-source table records that boundary.

## Reproduce

```sh
python3 checks/verify.py
python3 checks/source_audit.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
cd ..
python3 checks/make_submission.py
```

The checker verifies the symbolic identities and tests the sign of the one-sided resolving derivative. See [local verification](SUBMISSION.md) for the toolchain and Comparator configuration.

## Remaining work

Determine all closest forests and whether the minimum set has exactly two elements for any parameter range; prove useful uniqueness criteria away from the symmetric family; develop a globally certified projection algorithm; and study statistical procedures that return a set of means or explicitly account for symmetry-breaking choices. Connected examples for every `n > 4` would strengthen the independent-block extension.

## License

Apache-2.0.
