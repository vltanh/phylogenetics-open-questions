# EPA-ng scaler arithmetic

Lean proves the offset identities, capped and uncapped score bounds, optimization guarantees and unknown-query transition identity. It bounds likelihoods for mixtures of conditional sibling products and excludes the reported scores given the bit and reading thresholds. It proves the missing-split increment for oriented side families and the placement loss bound under a score margin. Source interpretation, floating-point execution, fixture counts, tree restrictions and empirical comparisons are outside Lean.

Run `lake build` and `lake env lean scripts/Audit.lean`. The [proof map](../README.md) relates the library to the manuscript. [Challenge](palomar/EPARateScalerFocus/Challenge.lean) lists comparison targets. [Solution](palomar/EPARateScalerFocus/Solution.lean) imports the implementation independently.
