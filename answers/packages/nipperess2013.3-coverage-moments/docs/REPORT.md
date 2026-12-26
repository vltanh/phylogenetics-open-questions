# Verification scope

## Correspondence with the manuscript

The finite model uses rational lengths and weights. Each mark has its own identity. A segment is specified by a list of groups that the sample must meet. The tree argument in Section 1 gives these lists. The reference code constructs them by a traversal of the subdivided tree.

- In Section 2, `Results` proves Theorem 1 and the interpolation identities. `Published` derives the observed-branch form in Table 1 of Chao et al. for a list of present branches. `Axis` proves Theorem 2. The parameter `d` in `endpoint` counts observations in doubletons. The reference value uses the direct ratio when defined and the manuscript convention otherwise.
- In Section 3, `Independence` and `Population` prove Theorem 3 from the finite product law. The product identities require normalized weights and hold algebraically without positivity. `joint`, `pdSteps` and `coverageSteps` prove the join and shape of the extrapolation expressions. The unseen length enters as a parameter.
- In Section 4, `Process` proves normalization, linearity and the forbidden-draw recursion. `Stopped` proves the weighted moment identities in Theorem 4. `crossing` selects successful prefixes and permits a depth weight. Use constant one for pooled results and an indicator for a specified depth.
- In Section 5, `grouped` proves the regrouping identity given the transition multiplicities. The histogram representation, its multiplicities, the path interpretation, the running-time bound and the Python implementation are justified outside Lean. The bootstrap and any assessment of statistical accuracy beyond the observed sample are outside the verification scope.

## Checks

The library and Solution admit only propositional extensionality, classical choice and quotient soundness. Challenge imports definitions and declares the independent targets. The axiom audit runs on the library and Solution. The local Comparator checks the Solution against Challenge with Lean, NanoDa and verified Con-Ron.

The finite tests compute path unions directly, enumerate held-out draws, check weighted interpolations and average over independent samples. They enumerate orders of distinct observations even when marks coincide. They compare first crossings by depth and in aggregate for interior marks, repeated categories, early crossings followed by falling coverage and unreachable targets.
