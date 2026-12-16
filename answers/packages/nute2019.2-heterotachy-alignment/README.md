# Selection, heterotachy and protein alignment error in BAli-Phy

[Question](../../../questions/nute2019.2.json) · [Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Experiment](docs/EXPERIMENT.md) · [Proof map](docs/FORMALIZATION.md)

On simulated protein quartets, sharing branch-rate patterns across adjacent sites raised mean BAli-Phy alignment error by 0.1387 (paired SE 0.0134) at an unchanged single-site distribution. Strong stable amino-acid preferences lowered raw error, yet fitting a homogeneous model to those sequences cost 0.0224 (SE 0.0036) relative to fitting the generating preference mixture. A shift in preferred residues increased error. Heterotachy can preserve every triplet distribution and still reverse a residue-weighted alignment decision.

The paired simulations measure selection and heterotachy effects under a fixed tree, branch lengths and inference budget. Same-input refits separate substitution-model effects from changes in the information available for alignment. The estimates concern these synthetic protein conditions and a common RS07 indel prior. They do not identify the causes of disagreement with structural benchmarks.

## Verification

Lean verifies the quartet probabilities and marginals, posterior odds, reversal and regret, block covariance, fitness generator and transition law, pair-error identities and standard-error formula. The manuscript specifies how the simulation implements these models. The executable checks cover BAli-Phy outputs, empirical estimates and decoding paths. The Lean proof does not certify MCMC convergence or external software.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Use Python with PyYAML and the pinned Lean toolchain.

```sh
python3 -B checks/verify.py
python3 -B checks/replay.py --jobs 4
python3 -B checks/analyze.py
python3 -B checks/package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
```

[Lean guide](lean/README.md) · [Comparator](lean/palomar/HeterotachyAlignment/comparator.json) · [Source archive](submission/palomar-source.zip)

Michael Nute, Ehsan Saleh and Tandy Warnow posed the question. Benjamin Redelings, Marc Suchard and contributors developed BAli-Phy. The-Anh Vu-Le directed the research.
