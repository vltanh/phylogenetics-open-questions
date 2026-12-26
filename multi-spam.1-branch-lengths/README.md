# Multi-SpaM: exact score-ascertainment correction toward branch lengths

**Question:** `multi-spam.1`, Dencker et al. (2020), [original paper](https://doi.org/10.1093/nargab/lqz013).

**Original question: Partial. Scoped result: Claimed, source-reviewed research draft.**

The result characterizes the maximal acceptance-preserving column-reuse rule that does not inspect the held-out column. It works for any finite number of taxa and any symmetric integer score whose global minimum is attained by two distinct symbols. A failure-graph argument turns enumeration of all possible replacement site patterns into one row-margin test.

For the published DNA matrix, retain a column exactly when some anchor's pair scores, after removing the column, are all at least `threshold + 125`. On predetermined homologous iid candidate blocks with only the stated score gate, the population ratio of retained feature totals to retained column counts recovers every original site feature. A direct finite iid-law Lean draft connects actual columns, actual score acceptance, and these observables. Standard Jukes–Cantor and quartet inverses provide the distance/branch interface.

## Material sampling limitation

This does **not** correct the existing adaptive Multi-SpaM sampler. Its reference/partner selection, occurrence removal and RAxML rejection introduce extra ascertainment. Source audit also found that the public code includes match-position scores and uses a non-strict threshold. The program requires explicit `predetermined-score-only` input semantics, threshold and seed-score offset. A rational counterexample shows why this matters: true mismatch `1/10` becomes `4/43` after reference-success weighting even with our postfilter.

## Contents

- `docs/paper.tex`: paper and complete mathematical proofs; root packaging builds `paper.pdf`.
- `lean/MultiSpam/`: draft Lean proofs; no compilation was requested or performed.
- `lean/palomar/MultiSpam/`: independent Challenge, Solution, comparator and v0.4 metadata.
- `checks/extract_branches.py`: exact column extraction, optional rejecting-column certificates, pair distances and known-topology branch fitting.
- `checks/verify.py`, `checks/verification.json`: exhaustive finite graph cases and rational probability checks.
- `RESEARCH.md`: source audit, novelty boundary and remaining original scope.
- `VERIFICATION.md`: evidence and explicit verification limits.

Run from this directory:

```bash
python checks/verify.py
python checks/extract_branches.py checks/example.json --output checks/example-output.json --certificates
python lean/scripts/audit.py
python lean/scripts/build_submission.py
```

Python extraction uses the standard library. Optional full-tree nonnegative least squares uses NumPy and SciPy. It rejects rank-deficient edge systems and missing/saturated distances are reported explicitly. Finite-sample ratios are estimates; exact finite-sample unbiasedness and uncertainty bounds are not claimed.

## Formal status

Source proofs contain no `sorry`, new axioms or `native_decide`. Challenge is standalone with `import Mathlib`; definitions and target signatures are generated from the source. Static audits check that correspondence and the official Palomar v0.4 schema. These checks do not establish Lean elaboration or kernel acceptance. All numbered paper results have corresponding target statements, with the nonzero-denominator and Jukes–Cantor model assumptions retained.

The result does not establish biological homology, repair block-level rate-mixture bias, handle within-block indels, prove consistency for overlapping genome windows, or formalize the numerical branch fitter. Novelty is a bounded literature-search assessment rather than certification.
