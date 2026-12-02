# Choosing weights for Gaussian comparisons with the best model

For `shimodaira2001.1`, the question is whether to use unit weights (MC)
or inverse standard deviations (MS) in the maximum of log-likelihood
contrasts. Both rules use separate all-tie calibration for each candidate.
[Shimodaira (2001), §§2–3](https://doi.org/10.1081/STA-100105696)

In the known-covariance Gaussian experiment, both orders of expected
confidence-set size occur in the same covariance family with three
candidates and a unique best model. For independent contrasts against a
tested candidate, a monotone scalar equation gives the exact minimax
weights for specified single-challenger shifts. MS is the unique optimum
when those shifts are equal in standard-deviation units. For correlated
Gaussian contrasts a finite grid gives an additive design-risk bound with
coverage. The claims apply to a designated best model. They use
prespecified weights and exact calibration under known covariance.

Related methods study standardized discrepancies, adaptive screening or
other calibration schemes. The manuscript compares their guarantees and
optimization criteria. [Eckman, Plumlee and Nelson, §§5–6](https://informs-sim.org/wsc20papers/302.pdf) ·
[Chen, Brannath and Futschik, §4](https://doi.org/10.1002/bimj.202300242) ·
[Shimodaira (2002), pp. 493–494](https://doi.org/10.1080/10635150290069913)

## Package

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Numerical replay](checks/check.py) and [results](checks/results.json).
  Run `python checks/check.py` from this directory. It compares 3,840
  alternative calibrated rows and uses a Gaussian quantile mesh to check
  the two directions of the expected-size comparison at standard deviations
  \((0,1,40)\). These finite examples use ordinary floating-point arithmetic.
  The paper proves strict inequalities independently of quadrature.
- [Draft Lean definitions](lean/ShimodairaWeights/Defs.lean) and
  [theorem statements](lean/ShimodairaWeights/Main.lean). Nine proof
  obligations are marked `sorry`. Lean and Comparator compilation are
  deferred.
- [Standalone Palomar source](palomar-source.zip) and [SHA256](palomar-source.zip.sha256).
  The archive includes the manuscript, pinned Lean and Mathlib dependencies,
  Challenge and Solution modules, Comparator configuration and statement map.

Hidetoshi Shimodaira formulated the problem and supplied the calibration.
The-Anh Vu-Le directed the research. OpenAI Codex developed the comparison
and optimization proofs, numerical replay and Lean draft.
