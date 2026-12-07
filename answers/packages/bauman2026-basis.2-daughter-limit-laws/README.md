# Covariance and joint limit laws for Yule daughter-number statistics

The manuscript gives exact finite-sample covariances and an eventual covariance per leaf for pairs of daughter numbers. A fixed vector of distinct daughter numbers has a nonsingular Gaussian limit. For fixed symmetric additive tolls, subcritical growth and continuously profiled critical growth give Gaussian limits at their respective scales. A continuously profiled supercritical toll gives an explicit split cascade. The limiting blocks are independent, and their covariances are explicit.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md) and [credits](docs/CREDITS.md)
- [Exact rational checks](checks/verify.py)
- [Lean definitions](lean/YuleDaughterLimits/Defs.lean) and [finite moment proofs](lean/YuleDaughterLimits/Main.lean)
- [Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python3 checks/verify.py` from the package root for exact shape enumeration, cross-moment and slope checks, positive-definiteness checks on a finite matrix, and polynomial integrals for the critical and quadratic Colless examples.

From `lean/`, run `lake build YuleDaughterLimits YuleDaughterLimits.Solution` and `lake env lean scripts/Audit.lean`. The Lean proofs cover the root split, normalization of the shape weights, finite expectations and covariances, the transfer of an exact root covariance tail, and the four-leaf covariance. The manuscript proves the daughter-specific cutoff and positive definiteness, root-profile centering and joint limit laws.
