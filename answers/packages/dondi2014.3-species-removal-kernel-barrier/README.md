# A kernelization barrier for species-removal gene-tree correction

**Question:** `dondi2014.3` (2014), polynomial kernels for Minimum Leaf Removal and Minimum Species Removal.

**Status: Partial.** The species-removal kernel barrier is established in this draft; the individual-leaf-removal part remains open here.

## Result

**Minimum Species Removal has no polynomial compression, hence no polynomial kernel, unless NP is contained in coNP/poly.** This remains true for the stronger parameter consisting of the deletion budget plus the number of species.

A concrete reduction from an arbitrary CNF formula on `n` variables produces one binary gene tree and one binary species tree, deletion budget `n`, and exactly `3n+6` species. Every species is sampled. Satisfying assignments correspond bijectively to all feasible repairs within the budget. Counting such repairs is therefore #P-complete by a parsimonious reduction.

The proof allows unrestricted gene-copy multiplicities. It does **not** settle polynomial kernels for individual-leaf removal or bounded copy multiplicity. Fixed-parameter tractability is compatible with this lower bound.

## Deliverables

- [Paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Lean source](lean/SpeciesRemovalKernel/) and [Palomar Challenge/Solution](lean/palomar/SpeciesRemovalKernel/).
- [Manuscript-to-Lean correspondence](PROOF_CORRESPONDENCE.md) and [individual leaf-removal observation](docs/individual-leaf-removal.md).
- [Exact checks against literal LCA reconciliation](checks/verify.py).
- [Submission archive](submission.zip), file manifest `SHA256SUMS`, and archive digest `submission.zip.sha256`.

## Verification status

Lean, NanoDa and verified Con-Ron accepted all 11 targets. Build the pinned Lean project with `lake build` from `lean/`.

The new concrete tree reduction and bijection are proved in source. The compression theorem explicitly assumes the classical SAT compression lower bound and polynomial-time composition. The manuscript supplies the reduction's polynomial construction accounting; a machine-level runtime formalization is outside the scope.

Independent checks compare literal LCA reconciliation with exhaustive truth assignments on 98 formulas and 26,362 deletion sets, yielding 196 assignment/repair pairs. They include zero variables, empty and tautological clauses, and verify invariance under restricting the species tree after deletions.

```sh
python3 checks/verify.py
python3 checks/prepare_submission.py --check
python3 checks/package.py
```

The-Anh Vu-Le directed the work. OpenAI Codex agents developed and independently reviewed the mathematics and source. Specialist human review and final priority confirmation remain pending. Apache-2.0, following the parent repository.
