# Exact Fréchet means on a signed pendant family in Towering space

Draft answer to `valdezcabrera2026.4`, the proposed Fréchet mean and principal path tools in [Valdez-Cabrera and Willis, §5](https://doi.org/10.1016/j.aam.2026.103091).

Each mobile leaf has two specified attachment vertices on a fixed anchor core. A signed coordinate records its side and pendant length, and zero represents its absence. If the protected anchor and carrier lengths exceed three sample radii, the signed sample mean gives the unique global Fréchet mean in the Towering quotient. The proof includes competitors with arbitrary topology and leaf sets. The chart also supplies exact principal geodesic segments by weighted PCA, with optimality over the affine lines of the chart.

The example has signed mean $(0,1/3)$ and Fréchet variance $56/9$. Its first mobile leaf is absent at the mean. General principal path optimization and means outside the protected sample family remain open.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex) and [source audit](SOURCE_AUDIT.md).
- [Exact mean and covariance](checks/signed_mean.py), [example](checks/example.json) and [executable checks](checks/verify.py).
- [Lean definitions](lean/SignedMeans/Defs.lean), [theorem targets](lean/SignedMeans/Main.lean), and [standalone Palomar source archive](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 checks/verify.py
python3 checks/signed_mean.py checks/example.json
```

The scripts use the Python standard library and rational input. The result includes the weighted mean, Fréchet variance, covariance for an ordinary symmetric eigensolver, and the mean tree's leaf set and split lengths. Split sides are oriented away from the hub anchor, except that the hub's own pendant is the singleton containing that anchor.

Lean 4 is pinned to `v4.37.0-rc1` and mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Four theorem targets have unfinished proofs. Lean and Comparator checks are deferred. The manuscript and tests use the legal zero-length transitions of the Towering metric.

María A. Valdez-Cabrera and Amy D. Willis posed the question. The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6.2) assisted with the source audit, proofs, exact checks and Lean drafting. The package is licensed under Apache-2.0.
