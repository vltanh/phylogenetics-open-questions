# psar.4: probability weighting for distinct alignment ensembles

**Status: Partial.** The finite weighting question is answered for an explicitly declared sampling design and target law. Integrating actual PSAR/HMM probabilities and demonstrating better biological error detection remain open. Horvitz–Thompson inclusion weighting is established prior work, explicitly credited here.

## Results

- The only fixed linear weights that are unbiased for every feature satisfy `inclusion_probability × weight = target_mass`.
- For independent draws from overlapping contexts, inclusion is `1 − product(1 − proposal_probability)`; repeated contexts group by their sampling budgets.
- For **every sampling budget n ≥ 3**, no distribution-independent estimator that sees only the distinct Bernoulli support is unbiased for every Bernoulli parameter. The two-draw distinct mean is unbiased, making the boundary sharp.
- Probability weighting a draw that already comes from the same law can change the target; self-normalizing an unbiased inclusion estimator can introduce bias.
- In a separate multiplicity-preserving leave-one-row-out mixture, unchanged contexts dilute pair scores. A 100-context example has pooled score 0.98 and endpoint-conditioned score 0. This is not claimed as a floor for PSAR's distinct-file average.

The original PSAR implementation is audited at upstream commit `5e6967775bb7f2ec2c2de8dd497d2b96dcb7a77e`. The code deduplicates alignment strings and averages the resulting files. See [LITERATURE.md](LITERATURE.md).

[SELECTION.md](SELECTION.md) records the full Alignment quality repository screen, prior-work exclusions, and the order of the selected research tasks.

## Files and reproduction

- [Paper PDF](docs/paper.pdf), [editable paper](docs/paper.md), and [LaTeX](docs/paper.tex).
- `lean/PsarWeights/Defs.lean` and `Main.lean` contain the formal definitions and proofs.
- `lean/palomar/PsarWeights/` contains the independent Challenge, the standalone Solution, the Comparator configuration and v0.4 metadata.
- `src/score.py` computes exact rational scores from complete proposal tables.
- `examples/`: mixture and range-obstruction examples.
- [THEOREM_MAP.md](THEOREM_MAP.md), [VERIFICATION.md](VERIFICATION.md), [CHECKPOINT.md](CHECKPOINT.md), [SUBMISSION.md](SUBMISSION.md).

Run from this directory:

```bash
python checks/verify.py
python src/score.py examples/stratified.json
python src/score.py examples/range-obstruction.json
python checks/audit.py
python checks/package.py
```

The scorer reports an unbiased HT estimator, which can exceed 1, and an optional self-normalized score, which is generally biased. Neither is a calibrated probability of biological correctness. Because complete finite tables are supplied, the exact target is also reported transparently.

**AI reviewed and Lean verified.** The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The formal results assume a declared finite design. The biological accuracy of a PSAR sampling law needs separate validation.
