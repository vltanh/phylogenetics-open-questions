# When a BAli-Phy alignment can be accurate before the chain mixes

[Question](../../../questions/gupta2021.1.json) · [Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/REPORT.md) · [Prior work](docs/PRIOR_WORK.md) · [Credits](docs/CREDITS.md)

Every optimum of the BAli-Phy 3.5.0 weighted column score disagrees with the reference on at most twice the mean number of discrepant residues in the retained samples. The factor is sharp even if the reference path is unavailable. In a reversible block model, exact decoding by every optimum is equivalent to a strict match majority in every block. Conditional on the scalar history $z$, success has probability $q(z)^b$ for $b$ blocks with single-block majority probability $q(z)$. A trace of length 120 gives a per-variable ESS display of 4 and conditional success above 0.99999 for 900 blocks.

This mechanism separates scalar mixing, alignment mixing and accuracy of a decoded alignment. The reported summaries alone do not identify the cause of the accuracy observed by Gupta, Zaharias and Warnow. Testing that attribution requires the retained traces.

## Using the certificates

A high score relative to the sampled paths tightens the discrepancy bound. Local column widths limit the missing and extra pairs. The scalar example uses a finite binary trace and a conditional product law for its emissions. The stationary ESS formula describes a different diagnostic.

## Verification

Lean proves the sharp residue and pair discrepancy bounds, exact majority criterion, conditional success probability, worst history, Markov mixture, reversible balance, stationary scalar ESS, transient total variation and pulse bounds. The paper links the real-arithmetic model to the software and interprets selection based on modes, limiting regimes and study measurements.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

From the package root use Python with PyYAML and the pinned Lean toolchain.

```sh
python3 -B checks/verify.py
python3 -B checks/package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/comparator.py
sha256sum --quiet -c MANIFEST.sha256
```

The [exact checker](checks/verify.py) constructs emitted graphs, compares score and pair bounds for arbitrary candidates, tests a missing reference at equality, evaluates conditional majority probabilities and computes the diagnostic directly from scalar data.

[Lean guide](lean/README.md) · [Comparator](lean/palomar/Decoding/comparator.json) · [Lean archive](submission.zip)
