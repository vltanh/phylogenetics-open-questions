# Monotone length weighting for quartet species trees

**Question:** `wastral.2` (Zhang–Mirarab, 2022). **Status:** partial result; source-reviewed, uncompiled Lean proof draft.

This package derives the joint MSC law of quartet topology and total pendant length. The conditional probability of the species quartet decreases with length. Every admissible nonnegative length weight therefore retains the correct latent quartet majority, and every nonincreasing length weight preserves consistency of every independent finite mixture of calibrated reset channels. The exact boundary is sharp: a weight preserves all support-consistent reset channels if and only if it does not lower the coalescent contrast.

For the original wASTRAL-h exponential weight, exact length retention is unnecessary. Topology-blind noisy estimated lengths suffice when their conditional expected exponential weight decreases with true length. A monotone noise coupling is one broad sufficient condition, without any small-error or variance requirement. Exact rescue and quality/rate-dependent reversal examples show both the gain and the remaining independence boundary.

## General weight theorem

Write the true pendant sum as `L + 2T`, with species internal length `f > 0`. The signal density and one discordant density of `T ≥ 0` are

`c(t) = exp(−t) min(t,f)` and `b(t) = exp(−t)(1−exp(−2 max(t−f,0)))/2`.

The total density is `D = c + 3b`. Conditional contrast is

`h(t) = f/[f + 3(1−exp(−2 max(t−f,0)))/2]`.

For a nonnegative measurable weight with `0 < Z = ∫wD < ∞`, the weighted contrast is `η_w = ∫wc/Z`. It always satisfies `η_w ≥ f/(f+3/2) > 0`. Nonincreasing weights satisfy `η_w ≥ θ = 1−exp(−f)`, which is exactly the condition for preserving every support-consistent calibrated reset channel. If `η_w < θ`, the paper gives an explicit valid channel with a strict correct support winner and an incorrect weighted winner.

A noisy metric model covered by the theorem is `estimated_length = max(ε, A(U)(L+2T)+B(U))`, with `ε > 0`, `A ≥ 0`, and arbitrary independent noise. The expected exponential weight is nonincreasing even when the bias or variance is large. The condition concerns the same expected weight for every true/reported topology and channel class given `T`; arbitrary topology-dependent length errors are not covered.

## Exact exponential formula

Write `k = 1 + 2λ`, `z = exp(−kf)`, and `g = exp(−λL)`, where `f` is the species-quartet internal length and `L` its pendant-length sum. For either rooted species-quartet shape, the correct and two discordant length-weighted MSC masses are

`g × ((1−z)/k² + z/[k(k+2)], z/[k(k+2)], z/[k(k+2)])`.

The normalized contrast is `η = r/(r+3)`, with `r = (k+2)(exp(kf)−1)/k`, and satisfies `η ≥ 1−exp(−f)`. Calibrated reset-channel score gaps are affine increasing functions of this contrast, yielding the preservation theorem and an exact threshold.

## Files

- `docs/paper.tex`, `docs/paper.pdf`: draft manuscript and its theorem correspondence.
- `lean/HybridConsistency/`: integrated-history, density, actual measure-integral, calibrated-channel, and finite-objective proof drafts.
- `lean/palomar/HybridConsistency/`: independent Challenge/Solution, comparator configuration, and v0.4 metadata.
- `checks/verify.py`: exact rational history, score, and witness checks.
- `checks/independent_ctmc.py`: independent literal 25-state Kingman reward-process calculation, using SymPy.
- `checks/verify_weighting.py`: symbolic density integrals and sharp channel identity, 1,200 exact finite association checks, and 15 high-precision quadrature cases.
- `RESEARCH.md`: selection, novelty screening, stopped extensions, source interpretation.
- `VERIFICATION.md`: validation receipts and exact formal boundary.
- `SUBMISSION.md`: Palomar preparation and remaining execution steps.

## Exact scope

The initial model produces actual four-leaf metric trees by retaining all five scaled unrooted edge lengths and changing their split. The extension allows noisy positive reported lengths and explicitly constructs genuine quartet trees with them. The channel class remains independent of the metric genealogy. For larger trees, the objective theorem applies to a coherent joint observation law satisfying the stated quartet marginals. Arbitrarily and independently rewired quartet tables are not asserted to be coherent whole gene trees.

There are **53 synchronized Palomar targets**. Lean begins with explicitly integrated finite Kingman histories and density functions, and directly proves the probability-integral association and noisy-kernel monotonicity results. The MSC construction, elementary Laplace/cutoff integration and uniqueness identification, conditional-expectation observation-model reduction, strong law, and classical quartet determination are explicit analytical bridges. The mean-contrast identity is an explicit premise in the main integral preservation theorem. No compilation, kernel check, executed axiom audit, Comparator/NanoDa acceptance, external Palomar submission, or independent human review is claimed.

**Source:** [Zhang and Mirarab (2022)](https://doi.org/10.1093/molbev/msac215). The source already introduced the weighting and calibrated reset-channel model; this draft does not claim those as new.
