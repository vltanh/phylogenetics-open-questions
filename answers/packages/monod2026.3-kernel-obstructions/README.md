# Partial: tropical radial kernels and energy statistics

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The nugget theorem allows a nonnegative off-diagonal constant and an additional nonnegative diagonal term. Fixed-size counterexamples have their own hypotheses. This limits positive semidefinite kernels across taxon counts. The fixed-dimension continuous restriction uses the separate analytic argument in the paper.

**Question:** `monod2026.3`. reinterpret statistical methods through tropical tree geometry.
**Result status:** **Partial**. The broad programme is not claimed solved.

## What this directory establishes

1. Every finite metric on `q` observations has an explicit isometric realization by positive fully resolved rooted caterpillars on `q+1` taxa. All trees have one labelled topology and can have a common physical diameter.
2. A radial profile `ψ(d_tr)` is PSD on every such sample for **all taxon counts** exactly when it is a constant `B ≥ 0` at every positive radius and has value `A ≥ B` at zero. This includes repeated/projectively equal observations. Continuity at zero forces `A = B`.
3. Every finite configuration in three-dimensional supremum norm embeds into one fixed caterpillar topology for **each fixed n ≥ 7**. Misiewicz's **published 1989 theorem**, transferred through this coordinate bridge, therefore forces every continuous radial PSD profile to be constant for each such fixed `n`.
4. An exact eight-observation, four-taxon certificate gives a tropical-distance quadratic `cᵀDc = 4`, a negative Laplace Gram quadratic at every positive bandwidth after scaling, and energy `−4/625` between two probability laws. A fully resolved, positive, common-diameter perturbation gives `171/100` and energy `−171/62500`, and extends isometrically to every `n ≥ 4`.
5. Every positive power fails CND on some single-topology sample. A three-taxon tripod separately gives a squared-distance quadratic of `6`.
6. Centered pairwise coordinates give a projectively injective, translation-invariant and permutation-equivariant feature map. The usual characteristic Euclidean Gaussian on these features is a **standard credited alternative**, not a new Gaussian-kernel theorem.

The small four-taxon obstruction crosses tree topologies. Within a fixed four-taxon caterpillar topology, the three-height oscillation distance is an L1 pullback and the ordinary Laplace kernel is valid. Fixed `n = 4, 5, 6` full-space continuous radial classifications and discontinuous fixed-`n` classifications are **not settled here**.

## Prior work and the scope of the contribution

Read [LITERATURE_AUDIT.md](LITERATURE_AUDIT.md) and [REPOSITORY_AUDIT.md](REPOSITORY_AUDIT.md). The source question dates to the 2018 preprint of the paper published in 2026. The audit covered the main tree, fetched refs/history and all 286 PRs in the initial snapshot. No earlier approach to this question was found there. Distribution questions were excluded because PR 275 already addressed them.

The ambient tropical distance-column embedding is due to **Johnson–Kambites (2014), Corollaries 5.7–5.8**. Generic radial-kernel impossibility is classical; **Misiewicz (1989)** already settled the continuous supremum-norm case. Schoenberg's kernel/CND equivalence, the negative type of L1, and Gaussian characteristic kernels are also prior results. The claimed contribution is the explicit restricted-tree realizations, their tree-space consequences, the self-contained all-taxa nugget characterization, and small exact tree certificates. The audit found no matching restricted-tree statement; this is not a guarantee of novelty.

These results concern PSD covariance kernels/RKHS methods and energy discrepancies. They **do not invalidate tropical KDE or normalized radial probability densities**: a nonnegative smoothing profile need not be a PSD covariance kernel.

## Files

- [docs/paper.pdf](docs/paper.pdf): manuscript; [TeX source](docs/paper.tex).
- [lean/TropicalKernels](lean/TropicalKernels): definitions and complete source proofs.
- [lean/palomar/TropicalKernels](lean/palomar/TropicalKernels): independent Challenge, separate Solution, Comparator configuration, schema-valid `formalization.yaml`, and an offline copy of the v0.4 schema.
- [FORMALIZATION_REVIEW.md](FORMALIZATION_REVIEW.md): exact scope and external theorem boundaries.
- [checks](checks): exact rational checks and package audit.
- [palomar-submission.zip](palomar-submission.zip): self-contained source submission bundle, following the reference directory layout.
- [SUBMISSION.md](SUBMISSION.md): submission contents and commands.

## Reproduction

The rational checker tests signed distance quadratics, the Laplace polynomial, binary triples, finite metrics and fixed-taxon cube embeddings. The source checker compares definitions and target types and validates the metadata. See `checks/requirements.txt` for the schema dependencies.

```sh
python checks/verify.py
python checks/independent_verify.py
python checks/cube_verify.py
python checks/source_audit.py
python lean/scripts/sync_challenge_defs.py --check
```
