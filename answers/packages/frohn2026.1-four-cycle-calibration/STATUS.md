# Review scope

**AI reviewed and Lean verified.** The [manuscript](docs/paper.pdf) gives a global sequence-length guarantee for a calibrated dyadic-closure procedure under independent-site DNA substitution. It covers binary level-1 networks with positive nontrivial character fidelities and the stated ordinary-edge and inheritance bounds.

The [Lean theorem](lean/FourCycleCalibration/Sampling.lean) proves the statistical implication for a prefix decoder. Its inputs include the quartet factorization, representative widths, independence and expectations of sign measurements, and the dyadic decoder properties. The [proof map](docs/FORMALIZATION.md) separates these hypotheses from the supporting Lean results and the graph arguments.

The local Comparator accepts the Solution with Lean, NanoDa and verified Con-Ron. The [verification instructions](VERIFICATION.md) describe the executable tests and the declaration audit. The implementation uses rational arithmetic for the finite examples and floating point for log contrasts.
