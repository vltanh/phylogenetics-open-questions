# Verification record

## Completed

- Mathematical review by the research agent and a separate coordinating agent.
- The coordinating agent independently enumerated all binary leaf assignments in 60 rational cases (1–10 leaves) and matched the finite formula.
- The package's separate exact checker enumerated 60 contracted cases and 340 complete internal/leaf Markov histories. It also checked 3,906 finite correlation lists, 5,704 extremal comparisons and 10 resolution comparisons. All calculations used `fractions.Fraction`; outputs are in `checks/verification-results.json`.
- The explicit finite Fitch table is connected to the mass convolution by `merge_pushforward`; symmetric edge transition and path multiplication are used to derive `comb_two_step` and `comb_factorization`. The latter is not a premise.
- Proof-source review fixed multiplication of the geometric induction identity, explicit positive-factor cancellation in equality cases, consistent power normalization in the coordinate bound, and the distinction between actual leaf count and the Lean recursion index.
- All definitions are copied exactly into Challenge and Solution. Solution replays the source proofs under the independent namespace with its own `FitchState` type. The static replay checker audits 22 target signatures and 63 theorem bodies.
- `formalization.yaml` validated against the official v0.4 schema (`formalization.yaml` repository release schema).
- The rebuilt PDF was rendered and visually inspected. The TeX log contains no unresolved references or overfull boxes.

## Pinned Lean verification

The November 30, 2026 build passed with pinned Lean and Mathlib. Comparator accepted the 22 targets in the Lean default and NanoDa kernels. The audit of all 126 library and Solution declarations found only `propext`, `Classical.choice`, and `Quot.sound`. The proof library and Solution contain zero admitted proofs. Independent human review and external submission remain pending.

## Paper/Lean agreement

All six numbered mathematical results map to declarations in the paper's table. The formal model uses finite endpoint laws and correlations. The exponential product identity is proved separately. Heights and positive-duration burst wording are the direct substitution `x=exp(-λh)`, `y=exp(-λ(h-b))` in the proved correlation bounds; the code does not claim a separate path-space stochastic process construction.

The convergence predicate is the ordinary absolute-error epsilon definition on natural sequences. The necessity/sufficiency proof is included, including the padded-coordinate convention and forced growth of list lengths. It is not replaced by only algebraic fixed-point calculations.
