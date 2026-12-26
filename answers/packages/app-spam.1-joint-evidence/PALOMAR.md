# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/SpacedBayes/comparator.json`

Lean treats finite rational probabilities. Given equal slot marginals and a fixed label histogram, exchangeable_labels derives the conditional test-label law. Theorems rank_identity, rank_coverage and exchangeable_coverage prove the resulting miss bound. The library treats fitted risk, posterior calibration, histogram factorization and the strict example. The paper explains the symmetry under conditioning, the multinomial counting factor and the interpretation of sequence summaries. The executable is tested separately.
