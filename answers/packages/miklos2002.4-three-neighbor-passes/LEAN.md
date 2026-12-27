# Verification scope

Miklós Section 3 proposes a TKF91 version of local overlapping-star optimization. The original Sankoff sweep chooses a center word and three incident pair alignments using additive edit costs. Holmes and Bruno derive TKF91 Viterbi refinements with the relative alignment of the neighbors fixed in the node move. Jensen and Hein supply the full conditional three-star kernel used by the draft. [Miklós](https://doi.org/10.1006/bulm.2002.0300) · [Sankoff, Cedergren and Lapalme](https://doi.org/10.1007/BF01732471) · [Holmes and Bruno](https://doi.org/10.1093/bioinformatics/17.9.803) · [Jensen and Hein](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A15n43.pdf)

The Lean pair-trace model consumes one or both words according to the ordered step. The whole-gap reversal exchanges insertion and deletion, and preserves compatibility and the matched anchors. The transition-factor proof compares reversed-and-mirrored interior gaps and their boundary factors. The full ordered edge equality combines this with the products of stationary factors across gaps and reversible emission weights at the anchors. The inward-to-outward factor follows at strictly positive endpoint stationary masses.

The center-only transition bound and maximum over any number of consecutive same-prefix steps are Lean results. The manuscript derives the complete star likelihood, the finite prefix recurrence with center-letter maxima and traceback, and its length and arithmetic-work bounds. Lean proves strict improvement when the exterior factor is positive and bounds an injective list of accepted states by the total summable mass and its positive starting weight, including the floor bound on strict updates. The global probability normalization, actual sweep model and no-change-pass characterization follow from the manuscript argument.

The synthetic executable checks compare the prefix optimizer with exhaustive block maxima. They also check transition weights and monotone passes. An independent newborn-queue computation verifies the ordered reversal and block maxima without using the transition-row scorer to obtain expected values. The work and memory bounds count arithmetic operations and table entries.

Run the Lean commands from the `lean` directory of the extracted archive.

~~~sh
lake +leanprover/lean4:v4.37.0-rc1 build
lake +leanprover/lean4:v4.37.0-rc1 env lean scripts/Audit.lean
lake +leanprover/lean4:v4.37.0-rc1 comparator --config=palomar/ThreeNeighbor/comparator.json
~~~
