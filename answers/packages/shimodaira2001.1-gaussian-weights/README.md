# Choosing weights for Gaussian comparisons with the best model

MC uses unit weights and MS uses inverse standard deviations in the maximum of log-likelihood contrasts. Both calibrate each candidate at all ties. In the known-covariance Gaussian experiment, either rule can give the smaller expected confidence set, even with a unique best model in the same covariance family.

For independent standardized contrasts and prespecified single-challenger shifts, the minimax rule equalizes the false-retention probabilities. Equal standardized shifts give the MS cutoff. For dependent contrasts with standard normal marginals, an upward grid preserves coverage and controls the loss for a finite design set. The coverage guarantee applies to each designated best model and uses prespecified cutoffs.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Lean claim map](docs/CLAIM_MAP.md) and [Lean library](lean/ShimodairaWeights/Main.lean)
- [Numerical results](checks/results.json) and [independent quadrature](checks/independent.py)
- [Standalone Lean source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Run the numerical checks from the package directory, and build Lean from its project directory.

```sh
python checks/check.py
python checks/independent.py
cd lean
lake build
lake env lean scripts/Audit.lean
```
