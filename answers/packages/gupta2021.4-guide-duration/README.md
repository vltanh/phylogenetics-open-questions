# When a longer joint alignment run loses to a fixed guide

[Question](../../../questions/gupta2021.4.json) · [Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/REPORT.md) · [Prior work](docs/PRIOR_WORK.md) · [Credits](docs/CREDITS.md)

In Gupta et al. Table 1 the reported 500-hour BAli-Phy run beats the guided four-hour run exactly for mixture weights satisfying $463a+111b<33$ on 1000M1, 1000M3 and RNASim1 in order. For equal relative weights, the guide wins for every bounded completion and rounding correction exactly when these cases have total weight above $375/434$. In an abstract alignment model the mean state frequencies give sharp bounds on decoder risk. Changing only the transition rate reverses the comparison at every positive retained sample size.

The population ordering of the actual timed runs remains open. Table 1 has one paired replicate per condition. Under hypothetical independent draws of bounded contrasts, the reported vector can occur with probability $4133089/6166160$ even when the equally weighted mean losses tie. This is the sharp worst-case probability of the exact vector.

## Interpreting the bounds

Mixtures of pure choices and ties attain the bounds from mean visits. A refresh chain imposes additional restrictions. With a unique best label and positive posterior mass on the suboptimal starting label, the joint risk converges to the best fixed risk exactly when $n r_n$ tends to infinity. Here $n$ is the retained sample length and $r_n$ is the per-step probability of an independent refresh. The criterion holds for every burn-in length and modal tie rule. These parameters have no calibrated relation to elapsed hours.

## Verification

Lean proves the score and missing-case inequalities and the sharp null probability for independent bounded contrasts. In the finite block model Lean relates the weighted score to modal choices, computes sum-of-pairs risk, and proves sharp mixture bounds, finite reversals and the refresh criterion for convergence. The paper identifies the emitted paths with the supported choices and explains the published scores and the software objectives.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

From the package root use Python with PyYAML and the pinned Lean toolchain.

```sh
python3 -B checks/verify.py
python3 -B checks/package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/comparator.py
sha256sum --quiet -c MANIFEST.sha256
```

The [exact checker](checks/verify.py) builds emitted-state graphs, evaluates decoder objectives and mixed predictions, and compares finite-chain enumeration with the analytical bounds. It checks the attaining mixtures, centered second moments, benchmark arithmetic and extremal null laws.

[Lean guide](lean/README.md) · [Comparator](lean/palomar/GuideDuration/comparator.json) · [Lean archive](guide-duration-palomar.zip)
