# Covariance and joint limit laws for Yule daughter-number statistics

This package addresses `bauman2026-basis.2`. The manuscript gives an exact finite-sample covariance algorithm and a finite formula for the eventual covariance per leaf of two daughter numbers. A fixed vector of distinct daughter numbers has a nonsingular Gaussian limit.

For fixed symmetric additive tolls, the root profile determines the critical and supercritical limiting laws. The paper proves a joint Gaussian limit below and at the critical exponent, with separate normalizations, and an explicit split cascade above it. The three limiting blocks are independent. The paper gives a critical daughter toll with limiting variance $2/5$ and recovers the published quadratic Colless split equation.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md)
- [Exact rational checks](checks/verify.py)
- [Lean definitions](lean/YuleDaughterLimits/Defs.lean) and [draft theorems](lean/YuleDaughterLimits/Main.lean)
- [Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python checks/verify.py` from the package root. The script enumerates 2,056 ordered Yule shapes, checks 504 exact finite covariance comparisons and 1,632 exact eventual covariance values, and verifies positive definiteness for 16 daughter coordinates and the moments of the two root profiles. The probabilistic limit proofs are in the paper.

The Lean draft has seven unfinished theorem proofs. The joint limit is stated through characteristic functions and convergence of second moments. The paper also proves a coupled $L^2$ convergence result for the supercritical block. The Palomar archive pins Lean and Mathlib and includes the Challenge, Solution, Comparator configuration and metadata. Lean elaboration and Comparator execution were deferred.
