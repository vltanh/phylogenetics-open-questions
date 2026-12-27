# Calibrated Mahalanobis tests for Yule tree shapes

The result for [bauman2026-basis.5](../../../questions/bauman2026-basis.5.json) gives the exact full covariance ranks, proves the chi-square limit for every fixed linear projection of bounded-size daughter counts, and provides exact finite-sample calibration. The degrees of freedom equal the projection rank. An individual clade size near the square-root scale has a different, discrete limit.

The Python reference takes a rooted binary tree as nested JSON pairs. An integer, string or `null` represents a leaf. For example, save `[[1,2],[3,4]]` as `tree.json` and run:

```sh
python -B code/run.py tree.json --basis clades --max-size 2
python -B code/run.py tree.json --basis clades --max-size 2 --samples 999 --seed 1
python -B checks/verify.py
```

The first command returns squared distance 2 and exact upper-tail probability 1/3. The second uses the same exact null covariance and reports a conservative Monte Carlo rank p-value. Hold the feature choice fixed in advance. Enumerating the whole null support is practical for small feature sets. The sampled calculation can use a wider feature set without enumerating that support.

Read the [manuscript](docs/paper.pdf), [source audit](RESEARCH_NOTE.md), and [verification record](VERIFICATION.md). The [standalone Lean archive](palomar-source.zip) and [checksum](palomar-source.sha256) accompany the result. Lean proves the constant-score potential characterization, truncated potential vanishing, the root-split expectation and normalization, the zero-variance criterion, and finite-sample validity of the exact inclusive tail. The manuscript gives the covariance rank formulas, profile convolution, asymptotic calibrations, and randomized and simulated tails.

Daniel J. Bauman and Noah A. Rosenberg posed the question.
