# Alignment accuracy before mixing

Every maximizer of the BAli-Phy 3.5.0 weighted column score differs from the reference at most twice as often as a retained sample does on average, measured by residue columns. The factor is sharp even if the reference path is absent. In a reversible block model, conditional on any scalar mode history of length $m$, exact decoding has probability at least $1-b(4801/4900)^m$ for $b$ blocks. A finite trace has per-variable ESS display 4 and conditional success above 0.99999.

Lean verifies the mechanism, including pair-error bounds, poor alignment mixing and the finite scalar calculation. The model does not determine the cause of the accuracy reported by Gupta, Zaharias and Warnow. Testing that attribution requires the retained traces.

[Paper](../../../answers/packages/gupta2021.1-decoding-without-mixing/docs/paper.pdf) · [Proof map](../../../answers/packages/gupta2021.1-decoding-without-mixing/docs/REPORT.md)
