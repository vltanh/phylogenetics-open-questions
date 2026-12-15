# When is FastMulRFS consistent under duplication and loss?

[Question](../../../questions/fastmulrfs.2.json) · [Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/REPORT.md) · [Background](RESEARCH.md)

For independent gene families evolving from a single root copy by duplication and loss at positive rates, exact binary FastMulRFS is consistent precisely when the unrooted species tree uniquely maximizes the population split score. A finite recursion evaluates that score. With common positive rates on ultrametric trees every quartet is consistent, but five species suffice for inconsistency even under complete coverage. Without the clock a quartet suffices. Requiring full coverage can reverse the winner.

The criterion applies to strictly positive finite edge lengths and rates constant on each edge, with exact gene trees and every complete input split allowed. It covers unfiltered samples and screens requiring nonempty families, at least four species or complete coverage. A homogeneous counterexample has arbitrarily small adverse probability among families passing the four-species screen. The result concerns exact binary optimizers with arbitrary tie breaking.

## Reading the comparisons

Theorem 7 gives the population criterion, including ties and the sample-dependent candidate set. Section 7 computes the mean from the branching parameters. In Section 10, at $(L,T,\eta)=(4,20,1/10)$ the truth wins under the four-species screen and the rival wins under complete screening. The displayed margins use scores multiplied by the acceptance indicator. Conditional scores divide these values by the common admission probability.

## Verification

Lean verifies the finite-law consistency criterion under witness and dominance hypotheses, averaging for independent daughters, the split test, convolution and edge differential identities, ranked histories, restricted scores, coupling bounds given event estimates, adverse ratios and quartet inequalities. The manuscript supplies the branching law, general tree arguments, witnesses and event probabilities. The interval score comparisons use a separate Python checker.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

From the package root, use Python with PyYAML and the pinned Lean toolchain.

```sh
python3 checks/verify.py
python3 checks/scores.py
python3 checks/package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
```

[Ranked histories and bounds](checks/verify.py) · [Interval scores](checks/scores.py) · [Lean guide](lean/README.md) · [Comparator](lean/palomar/FastMulRFSCritical/comparator.json) · [Lean archive](submission.zip)
