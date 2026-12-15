# When a longer joint alignment run loses to a fixed guide

[Question](../../../questions/gupta2021.4.json) · [Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/REPORT.md) · [Prior work](docs/PRIOR_WORK.md) · [Credits](docs/CREDITS.md)

In Gupta et al. Table 1 the reported 500-hour BAli-Phy run beats the guided four-hour run exactly for mixture weights satisfying $463a+111b<33$ on 1000M1, 1000M3 and RNASim1 in order. For equal relative weights, the guide wins for every bounded completion and rounding correction exactly when these cases have total weight above $375/434$. In an abstract alignment model the mean state frequencies give sharp bounds on decoder risk. Changing only the transition rate reverses the comparison at every positive retained sample size.

The benchmark calculation reweights reported R0 scores. The theoretical result concerns exact modal decoding on a constructed sample space. The sampler rate has no calibrated relation to elapsed time. The population ordering of the actual timed runs remains open.

## Interpreting the bounds

The lower and upper curves depend on mean visit frequencies. Mixtures of pure choices and tied blocks attain the curves. A specified finite Markov chain may obey tighter bounds. The reversal uses a slowly refreshing chain and a chain that draws from the posterior on each step. Both start from the same state and use the same guide, posterior and sample length.

## Verification

Lean proves the benchmark and missing-case inequalities, decoder score identities, sum-of-pairs loss, sharp rational mixture bounds, path marginals and risk reversal for any positive retained sample length. The paper supplies the sequence construction, interpretation of the emitted graph, mapping to the software objectives and application to published scores. The finite-run theorems assume modal output on each block.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

From the package root use Python with PyYAML and the pinned Lean toolchain.

```sh
python3 checks/verify.py
python3 checks/package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
```

The [exact checker](checks/verify.py) builds emitted-state graphs, evaluates decoder objectives and mixed predictions, and compares finite-chain enumeration with the analytical bounds. It also checks the attaining mixtures and benchmark arithmetic.

[Lean guide](lean/README.md) · [Comparator](lean/palomar/GuideDuration/comparator.json) · [Lean archive](guide-duration-palomar.zip)
