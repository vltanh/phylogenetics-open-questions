# Exact coalescent tilting for hybrid quartet weights

**Question:** `wastral.2` (Zhang–Mirarab, 2022). **Status:** partial result; source-reviewed, uncompiled Lean proof draft.

For an explicit calibrated quartet-error model that retains the true metric quartet's pendant lengths, this package calculates the exact hybrid-score consistency region at every positive MSC internal branch length. A common rate multiplier, or an independent finite mixture of locus rates, preserves every support-consistent calibrated reset-channel mixture. A rational example strictly rescues an incorrect support-only winner. A second genuine four-taxon observation model shows that correlation of locus quality and rate can reverse consistency.

## Main formula

Write `k = 1 + 2λ`, `z = exp(−kf)`, and `g = exp(−λL)`, where `f` is the species-quartet internal length and `L` its pendant-length sum. For either rooted species-quartet shape, the correct and two discordant length-weighted MSC masses are

`g × ((1−z)/k² + z/[k(k+2)], z/[k(k+2)], z/[k(k+2)])`.

The normalized contrast is `η = r/(r+3)`, with `r = (k+2)(exp(kf)−1)/k`, and satisfies `η ≥ 1−exp(−f)`. Calibrated reset-channel score gaps are affine increasing functions of this contrast, yielding the preservation theorem and an exact threshold.

## Files

- `docs/paper.tex`, `docs/paper.pdf`: draft manuscript and its theorem correspondence.
- `lean/HybridConsistency/`: pure integrated-history model and proof drafts.
- `lean/palomar/HybridConsistency/`: independent Challenge/Solution, comparator configuration, and v0.4 metadata.
- `checks/verify.py`: exact rational history, score, and witness checks.
- `checks/independent_ctmc.py`: independent literal 25-state Kingman reward-process calculation, using SymPy.
- `RESEARCH.md`: selection, novelty screening, stopped extensions, source interpretation.
- `VERIFICATION.md`: validation receipts and exact formal boundary.
- `SUBMISSION.md`: Palomar preparation and remaining execution steps.

## Exact scope

At positive rate multipliers, the error mechanism produces actual four-leaf metric trees by retaining all five scaled unrooted edge lengths and changing their split. The zero multiplier is the unweighted boundary. For larger trees, the objective theorem applies to a coherent joint observation law satisfying the stated quartet marginals. Arbitrarily and independently rewired quartet tables are not asserted to be coherent whole gene trees.

Lean begins with the explicitly integrated finite Kingman histories. The standard exponential waiting law, continuous probability-space construction, strong law, and classical quartet determination theorem are cited background, not additional formalized theorems. All new finite score and integrated-history identities are matched to the paper. No compilation, kernel check, executed axiom audit, Comparator/NanoDa acceptance, external Palomar submission, or independent human review is claimed.

**Source:** [Zhang and Mirarab (2022)](https://doi.org/10.1093/molbev/msac215). The source already introduced the weighting and calibrated reset-channel model; this draft does not claim those as new.
