# Nonnegative generalized Pauplin indices for every circular split system

**Question:** `moulton2024.7`  
**Result: Claimed.** The draft answers the circular existence question and gives exact parameter counts for both the entire affine family and its nonnegative part. Publication priority and independent mathematical acceptance are not claimed.

## Result

Let `M` be the split–pair incidence matrix, with `s > 0` circular splits on `n >= 3` taxa. Let

\[
(Bt)_{S,x}=\frac12\sum_{y\ne x}M_{S,\{x,y\}}t_{xy}.
\]

A generalized Pauplin coefficient matrix depends on a right inverse `R` only through `t = R 1`. The possible `t` are **exactly** the solutions of `Mt = 1`. Given any right inverse `R0`, correct one column:

\[
R=R_0+(t-R_0\mathbf1)e_j^T.
\]

For a witnessing circular order, take `t = 1/2` on adjacent pairs and zero elsewhere. Each interval cut crosses exactly two cycle edges, so `Mt = 1` and `Bt >= 0`. This proves existence for **every** circular subsystem. The paper and Lean source also give explicit four-point columns for `R0`; circular full rank is proved, not assumed.

All possible coefficient matrices form `B t0 + B(ker M)`, of affine dimension

\[
\boxed{d=\operatorname{rank}B-s.}
\]

If every singleton split is present, `B` is injective, so `d = binom(n,2) - s`. In this case coefficient nonnegativity is equivalent to `t >= 0`.

The nonnegative part can have a smaller dimension. Let `Z` be the coefficient coordinates zero at **every** feasible point. Then

\[
\boxed{d_+=\operatorname{rank}B-\operatorname{rank}\begin{pmatrix}M\\B_Z\end{pmatrix}.}
\]

At most `sn` bounded rational LPs identify `Z`. The executable checks exact primal and dual certificates for these LPs. Rank-nullity, the minimal-face argument, linear programming, and the circular extraction formula are classical and credited; their application to the authors' index question is the claimed contribution.

## Deliverables

- `docs/paper.tex`, `docs/paper.pdf`: self-contained manuscript with complete proofs and a paper-to-Lean table.
- `lean/Pauplin/`: theorem-free definitions and the proof draft, including the literal source formula and the labelled circular interval model.
- `lean/palomar/Pauplin/`: independent Challenge and Solution, Comparator configuration and v0.4 metadata.
- `checks/pauplin.py`: exact rational construction, affine parameter count and certificate-checked nonnegative-face computation.
- `checks/verify.py`: independent exact checks against the original nested index formula.
- `SOURCE_AUDIT.md`, `REPOSITORY_AUDIT.md`, `SELECTION.md`: source fidelity, novelty-search scope and question selection.
- `submission/source.tar.gz`, `submission/SHA256SUMS`: reproducible complete submission archive and source digests.

## Verification

**Lean status: kernel-checked.** The pinned build, all **32 original theorem target audits**, and independent Comparator checks with both Lean and NanoDa kernels pass. The enforcing audit in `lean/scripts/Audit.lean` checks all **284 declarations** from the canonical library and independent Solution and finds only `propext`, `Quot.sound` and `Classical.choice`. There are **17 copied fixed definitions**; the Challenge alone contains 32 intentional theorem holes.

All original theorem/lemma headers and mathematical definitions are retained. Repairs concern linearity proof fields, finite sums, substitution and finite-index arithmetic. Comparator configuration now correctly treats the copied definitions as fixed context, since definition-synthesis targets must be holes. `checks/statement-fidelity.json` records the archival comparison, and `checks/verification.json` records the executed checks. Specialist human review and external Palomar submission remain pending.

The exact rational check suite passed:

- 120 circular systems, including every nonempty circular subsystem on three and four taxa and seeded systems on five through nine taxa.
- 219 prescribed-row-sum inverse corrections.
- 70 nonnegative-face calculations, each with exact primal feasibility and matching dual optimality certificates.
- Four-point inverse columns, literal-source index agreement, image-rank identities, all-singleton recovery and cases where the two parameter counts differ.

The implementation's LP solver is SymPy 1.14's rational simplex routine. Its outputs are checked using rational algebra; simplex running time is not claimed to be polynomial. Python refinement, automatic circular-order recognition and complexity formalization are outside the Lean boundary.

```sh
python checks/verify.py
python lean/scripts/sync_interfaces.py --check
python checks/validate_package.py
python checks/build_bundle.py --check
```

For downstream verification with the pinned Lean/Mathlib version:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/Pauplin/comparator.json
```

## Research scope and credits

The question is in Moulton, Spillner and Wicke (2024), Section 8, DOI [10.1007/s11538-024-01332-x](https://doi.org/10.1007/s11538-024-01332-x). Their Section 7 defines the exact index studied here. The separate question about maximum-sized noncircular independent split systems is outside this directory.

The-Anh Vu-Le directed the work. AI agents developed the argument, executable, Lean draft and manuscript, and the coordinating agent reviewed their correspondence. No human line-by-line review is asserted. The reference layout is `fischer2025-perfect.3-fixing-taxon-extremum`. License: Apache-2.0, as in the parent repository.
