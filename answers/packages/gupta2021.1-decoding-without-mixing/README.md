# When a BAli-Phy alignment can be accurate before the chain mixes

[Question](../../../questions/gupta2021.1.json) · [Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/REPORT.md) · [Prior work](docs/PRIOR_WORK.md) · [Credits](docs/CREDITS.md)

Every maximizer of the BAli-Phy 3.5.0 weighted column score differs from the reference at most twice as often as a retained sample does on average, measured by residue columns. The factor is sharp even if the reference path is absent. In a reversible block model, conditional on any scalar mode history of length $m$, exact decoding has probability at least $1-b(4801/4900)^m$ for $b$ blocks. A finite trace has per-variable ESS display 4 and conditional success above 0.99999.

Lean verifies the mechanism, including pair-error bounds, poor alignment mixing and the finite scalar calculation. The model does not determine the cause of the accuracy reported by Gupta, Zaharias and Warnow. Testing that attribution requires the retained traces.

## Using the certificates

A high score relative to the sampled paths tightens the discrepancy bound. Local column widths limit the missing and extra pairs. The scalar example uses a finite binary trace and a conditional product law for its emissions. The stationary ESS formula describes a different diagnostic.

## Verification

Lean models the emitted graph on valid alignments, empirical scores, ordered pair incidences, finite path laws and scalar correlations. It proves the sharp factor, the conditional decoding bound for fixed mode sequences, unconditional Markov bounds, stationary ESS, transient total variation and the finite diagnostic inequalities. The paper interprets the software, conditional law, asymptotic regime and source measurements.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

From the package root use Python with PyYAML and the pinned Lean toolchain.

```sh
python3 checks/verify.py
python3 checks/package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
```

The [exact checker](checks/verify.py) constructs emitted graphs, compares score and pair bounds for arbitrary candidates, tests a missing reference at equality, evaluates conditional majority probabilities and computes the diagnostic directly from scalar data.

[Lean guide](lean/README.md) · [Comparator](lean/palomar/Decoding/comparator.json) · [Lean archive](submission.zip)
