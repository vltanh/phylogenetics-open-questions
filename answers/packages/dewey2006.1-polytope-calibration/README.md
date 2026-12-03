# Selecting alignment parameters with finite-sample normal-cone certificates

Dewey, Huggins, Woods, Sturmfels and Pachter ask on p. 0614 of their 2006 paper for statistically grounded parameter selection from raw sequences using alignment polytopes. This package certifies a common Viterbi path over a held-out likelihood confidence set. It also reports simultaneous intervals for the true model's residue match probabilities by summing latent paths. Release of a parameterized decoder has finite-sample error at most the chosen error level under the PHMM and independent evaluation design. The guarantee concerns the decoder at the true parameter. The latent path itself may have low posterior mass.

The procedure treats fixed-support almost-surely terminating PHMMs with positive monomial path weights. It uses forward and backward to bound likelihoods and event posteriors, and Viterbi at box corners for the normal-cone decision. For a finite predictive mixture, the maximum-likelihood component is always a feasible witness. For strict separation on viable continuous boxes, sufficiently fine subdivision certifies the common path. Related references and exact scope are in [the source audit](SOURCE_AUDIT.md).

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact rational certificate code](checks/calibrate.py) and [three-state synthetic example](checks/synthetic.py)
- [Uncompiled Lean statements](lean/PolytopeCalibration/Main.lean), [dependency lock](lean/lake-manifest.json) and [Palomar data](lean/palomar/PolytopeCalibration/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

From this directory, run the Python 3 standard-library checks.

```sh
python checks/verify.py
python checks/synthetic.py
```

The correlated example reports the matched Viterbi path and a probability interval of `[3081/5123, 21/23]` for the target match. The equal-law example abstains and reports `[1/8, 7/8]`. The examples use only synthetic binary strings. The tests check path likelihoods and intervals against literal enumeration and check a finite sample-space calibration calculation.

The Lean draft states the likelihood guarantee for a finite observation space, its transfer to the report, finite-sample affinity bound, the corner and posterior rules, the expected false fraction, and the exact alias example. The paper handles countable observations and gives the continuity argument for subdivision. Lean and Comparator compilation are deferred. All nine proof bodies are explicitly unfinished. The standalone archive contains the definitions, paper, reference code and pinned Palomar project. Catalogue records link those artifacts to the question. Empirical accuracy and performance, dependent evaluation blocks and model misspecification are outside the guarantees.

The-Anh Vu-Le directed the work. OpenAI Codex developed the certificate, proofs, synthetic examples, executable checks and draft Lean statements. The original question and prior mathematical methods are credited in the paper.
