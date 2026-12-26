# Selecting alignment parameters with finite-sample normal-cone certificates

Dewey, Huggins, Woods, Sturmfels and Pachter ask on p. 0614 of their 2006 paper for statistically grounded parameter selection from raw sequences using alignment polytopes. This package certifies a common Viterbi path over a held-out likelihood confidence set. It also reports simultaneous intervals for the true model's residue match probabilities by summing latent paths. Release of a parameterized decoder has finite-sample error at most the chosen error level under the PHMM and independent evaluation design. The guarantee concerns the decoder at the true parameter. The latent path itself may have low posterior mass.

The procedure treats fixed-support almost-surely terminating PHMMs with positive monomial path weights. It uses forward and backward to bound likelihoods and event posteriors, and Viterbi at box corners for the normal-cone decision. For a finite predictive mixture, the maximum-likelihood component is always a feasible witness. For strict separation on viable continuous boxes, sufficiently fine subdivision certifies the common path. Related references and exact scope are in [the source audit](SOURCE_AUDIT.md).

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact rational certificate code](checks/calibrate.py) and [three-state synthetic example](checks/synthetic.py)
- [Lean proofs](lean/PolytopeCalibration/Main.lean), [dependency lock](lean/lake-manifest.json) and [Palomar data](lean/palomar/PolytopeCalibration/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

From this directory, run the Python 3 standard-library checks.

```sh
python checks/verify.py
python checks/synthetic.py
```

The correlated example reports the matched Viterbi path and a probability interval of `[3081/5123, 21/23]` for the target match. The equal-law example abstains and reports `[1/8, 7/8]`. The examples use only synthetic binary strings. The checks compare likelihoods, paths, and intervals with literal enumeration and verify calibration and reporting bounds on a finite sample space.

See [formalization scope](docs/FORMALIZATION.md) for the Lean and Comparator targets, and [credits](docs/CREDITS.md) for attribution. The manuscript gives the countable-observation guarantee and the convergence argument for subdivision. Empirical accuracy and performance, dependent evaluation blocks, and model misspecification are outside the guarantee.
