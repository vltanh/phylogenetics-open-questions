# Coherent Markov ancestry and log-det ordering

Work for catalogue question **allman2019.1** (Allman, Long and Rhodes, 2019): how robust is log-det species-tree inference to nonreversible substitution?

## Result and scope

The mathematical result proves the log-det ordering argument for arbitrary finite alphabets and arbitrary discrete or continuous mixtures of coherently transported Markov kernels. Detailed balance is not an assumption. Each class has an older law ρ and a younger law π = ρK. The two descendant transitions must agree, and the older transition must factor as K times the younger transition. Stationarity is not required. A positive-probability strictly mixing component makes the determinant ordering strict.

The key identity is the exact weighted variance decomposition

```text
Eπ[f²] − Eρ[(Kf)²] = Σᵢ ρᵢ Σⱼ Kᵢⱼ (fⱼ − (Kf)ᵢ)².
```

This yields the positive-semidefinite ordering of pair matrices `Pᵀ diag(π) P`, and the ordering survives continuous mixtures. The paper carefully distinguishes this transition-kernel theorem from the standard CTMC and multispecies-coalescent constructions used to interpret it.

**Verification checkpoint:** the mathematical paper, candidate Lean proof, independent checks and Palomar package files are present. Clean CI compilation is being used to check and repair the proofs; the current source must not yet be described as verified. The original broad question remains partial because arbitrary lineage-specific heterotachy and the complete CTMC/MSC generative bridge are outside the proved transition model.

## Paper and submission files

- [Manuscript](docs/paper.pdf) and [LaTeX source](docs/paper.tex): six pages, with motivation, literature, complete mathematical proofs and scope.
- [Submission archive](submission.zip): deterministic source/PDF package. Packaging does not imply accepted or verified submission.
- [Challenge](lean/palomar/NonreversibleLogdet/Challenge.lean), [Solution](lean/palomar/NonreversibleLogdet/Solution.lean), [Comparator configuration](lean/palomar/NonreversibleLogdet/comparator.json) and [metadata](lean/palomar/NonreversibleLogdet/formalization.yaml).

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/make_package.py --check
lake env lake comparator --config=palomar/NonreversibleLogdet/comparator.json
cd ..
python3 checks/verify.py
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The four deliberate `sorry` placeholders belong only to the independent Challenge; implementation and Solution contain none. The generated Challenge copies the definitions and theorem statements from the proof sources; `make_package.py --check` checks that synchronization.

The exact Python checks passed for 96 transported-law instances and 32 mixtures (alphabet sizes 2–5), including a strictly positive nonreversible kernel transporting unequal ancestral state laws. These finite checks do not substitute for the Lean proof of the unrestricted theorem.

## Files

- `lean/NonreversibleLogdet/Kernel.lean`: exact variance identity, weak/strict contraction, pair matrices.
- `lean/NonreversibleLogdet/Mixture.lean`: continuous-mixture positivity and strictness.
- `lean/NonreversibleLogdet/Determinant.lean`: determinant ordering.
- `lean/NonreversibleLogdet/Main.lean`: continuous-mixture and log-det theorems.
- `docs/`: manuscript source and rendered PDF.
- `checks/`: independent reproducible model checks.

## Source and attribution

E. S. Allman, C. Long and J. A. Rhodes, *Species Tree Inference from Genomic Sequences Using the Log-Det Distance*, SIAM Journal on Applied Algebra and Geometry 3 (2019), 107–127. DOI: <https://doi.org/10.1137/18M1194134>. The precise open direction is in Section 8. Determinant ordering is already Lemma 3.1 there; the proposed extension concerns the substitution assumptions.

Research and formalization by OpenAI Codex under the direction of The-Anh Vu-Le; independent mathematical review remains necessary.
