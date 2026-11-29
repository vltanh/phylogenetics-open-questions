# Nonreversible stationary kernels and log-det ordering

Work for catalogue question **allman2019.1** (Allman, Long and Rhodes, 2019): how robust is log-det species-tree inference to nonreversible substitution?

## Result and scope

The mathematical result proves the log-det ordering argument for arbitrary finite alphabets and arbitrary discrete or continuous mixtures of stationary transition kernels. Detailed balance is not an assumption. Each class has a positive stationary measure. The two descendant transitions must agree, and the older transition must factor as a stationary kernel times the younger transition. A positive-probability strictly mixing component makes the determinant ordering strict.

The key identity is the exact weighted variance decomposition

```text
Eπ[f²] − Eπ[(Kf)²] = Σᵢ πᵢ Σⱼ Kᵢⱼ (fⱼ − (Kf)ᵢ)².
```

This yields the positive-semidefinite ordering of pair matrices `Pᵀ diag(π) P`, and the ordering survives continuous mixtures. The paper carefully distinguishes this transition-kernel theorem from the standard CTMC and multispecies-coalescent constructions used to interpret it.

**Work in progress:** proof compilation and paper/Palomar packaging are underway. No claim of a completed original problem or a verified submission is made by this checkpoint.

## Files

- `lean/NonreversibleLogdet/Kernel.lean`: exact variance identity, weak/strict contraction, pair matrices.
- `lean/NonreversibleLogdet/Mixture.lean`: continuous-mixture positivity and strictness.
- `lean/NonreversibleLogdet/Determinant.lean`: determinant ordering (integration by parent agent).
- `docs/`: manuscript.
- `checks/`: independent reproducible model checks.

## Source and attribution

E. S. Allman, C. Long and J. A. Rhodes, *Species Tree Inference from Genomic Sequences Using the Log-Det Distance*, SIAM Journal on Applied Algebra and Geometry 3 (2019), 107–127. DOI: <https://doi.org/10.1137/18M1194134>. The precise open direction is in Section 8. Determinant ordering is already Lemma 3.1 there; the proposed extension concerns the substitution assumptions.

Research and formalization by OpenAI Codex under the direction of The-Anh Vu-Le; independent mathematical review remains necessary.
