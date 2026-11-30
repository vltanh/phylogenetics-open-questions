# Joint spaced-word evidence and finite-model placement uncertainty

**Question:** `app-spam.1` (Blanke and Morgenstern, 2021).

**Status: Partial for the original problem.** Blanke (2022), dissertation Section 4.4, already added LWR-like weighted-multiple-placement heuristics to App-SpaM; they were not true likelihood ratios, underperformed the original heuristic, and left count-plus-distance weighting unresolved. This package does not claim to invent placement weights. A precise finite-model answer is proved for combining filtered spaced-word match counts and mismatch-derived distances, with an exact Bayesian uncertainty calculation. It has *not* been integrated into App-SpaM or validated for real overlapping matches. The 23 accompanying Lean source targets are **uncompiled drafts**.

## Main result

Given branch priors and correctly supplied **joint** categorical outcome laws for a collection of conditionally independent blocks, the algorithm produces exact posterior edge weights, a minimum-cardinality credible placement set, and an optimal finite Bayes decision. A trial's categorical outcome can include the filtered-hit and mismatch pattern for **all reference sequences together**; the implementation never assumes different references are independent.

For a restricted but explicit count-based score filter, let `s_e` be the seed-hit probability, `p_e` the mismatch probability, `d` don't-care positions, and `A` accepted mismatch counts. The branch-dependent likelihood of `B` independent opportunities with `M` retained matches and `Q` total mismatches is

`(1 - s_e * beta_e)^(B-M) * s_e^M * p_e^Q * (1-p_e)^(d*M-Q)`, where

`beta_e = sum_{x in A} binom(d,x) p_e^x (1-p_e)^(d-x)`.

**The two signals must not be multiplied as independent likelihoods**: estimated distance is derived from the *same filtered matches*. For two equal-prior branches, two independent opportunities and one don't-care position,

- `edge0: s=1/4, p=1/4`, `edge1: s=3/4, p=1/2`;
- optimal error from both statistics: **13/64**;
- optimal error from match count alone: **1/4**;
- optimal error from the retained mismatch fraction (distance) alone: **1/4**.

The example proves strict complementarity *inside the stated model*. In contrast, identity-dependent substitution filters can make the count and mismatch-total insufficient; the general categorical interface retains richer data. Overlap and a shared query can induce dependencies across blocks and references. The supplied likelihood must account for both, or its posterior weights need not be calibrated.

## Files and reproduction

- [`docs/paper.pdf`](docs/paper.pdf) and [`docs/paper.tex`](docs/paper.tex) — five-page mathematical paper and proofs.
- [`src/joint_evidence.py`](src/joint_evidence.py) — standard-library exact fraction algorithm, including joint outcomes and credible sets.
- [`checks/verify.py`](checks/verify.py) and [`checks/results.json`](checks/results.json) — 80 randomized exact finite models; calibration, selection, risk and counterexample tests.
- [`lean/SpacedBayes`](lean/SpacedBayes) — 23 source-level Lean proofs/targets, with independent Challenge/Solution in [`lean/palomar/SpacedBayes`](lean/palomar/SpacedBayes).
- [`PROOF_MAP.md`](PROOF_MAP.md), [`SOURCES.md`](SOURCES.md), [`SELECTION.md`](SELECTION.md) — exact scope, prior art and repository screening.
- [`PALOMAR.md`](PALOMAR.md) and `submission.zip` — deterministic handoff package; no submission has occurred.

```sh
python3 checks/verify.py
python3 src/joint_evidence.py --example
python3 src/joint_evidence.py --input checks/example.json
python3 lean/scripts/sync_targets.py --check
python3 checks/check_metadata.py
python3 checks/build_submission.py
```

All numerical probabilities are exact rationals (`fractions.Fraction`). A supplied observation with zero probability under every candidate is rejected rather than assigned uniform confidence. Credible sets attain Bayesian *prior-predictive* coverage under the assumed joint model, **not** guaranteed frequentist or model-misspecified coverage. Posterior inference given the candidate likelihood table costs `O(B * number_of_edges)` exact arithmetic operations; preparing the table, storing a large joint alphabet and bit costs are separate.

**Not accomplished:** real App-SpaM HOXD70 collector integration, global greedy match dependencies, genome-wide overlap, unknown read offsets, estimated evolutionary parameters, real-data performance, or a practical runtime/accuracy comparison. `krepp` (2026) already provides likelihood-based genome-wide placement, so a new generic likelihood-based placement claim would be inappropriate.

## Formal boundary

The source-reviewed Lean draft formalizes algebraic posterior normalization, fibre calibration, two-class data-processing inequality, one-site seed likelihood factorization and the exact two-site witness. It does not formalize the full general multinomial sufficiency theorem, practical JSON/Python implementation refinement, or finite-sequence likelihood construction from a CTMC. Lean elaboration, kernel checking, axiom inspection, Comparator and NanoDa **were not run**. Only Challenge files intentionally contain proof holes.
