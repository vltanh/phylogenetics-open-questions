# Inconsistency of exclusion-only quartet scoring under DLCoal

The answer is negative under the source model's branch-specific population widths. For a resolved ultrametric tree with true split AB|CD, positive duplication and loss rates, and heterogeneous terminal widths, the expected count for AC|BD exceeds that of AB|CD by more than `lambda^2 / 10000`. Exact six-lineage counting gives the mechanism. The two species with surviving duplicate lineages favor their own pairing after exclusion. The paper bounds contributions from every other history, so the strong law gives inconsistency for any fixed member of the counterexample family. The result concerns the exclusion-only objective. Equal-width models and the full agglomerating objective are separate questions.

- [Manuscript](docs/paper.pdf), [TeX source](docs/paper.tex), and [source audit](SOURCE_AUDIT.md).
- [Exact enumerators and rational bound check](checks/verify.py).
- [Lean definitions](lean/ExclusionQuartets/Defs.lean), [Lean proofs](lean/ExclusionQuartets/Main.lean), and [standalone Lean source](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 checks/verify.py
```

The Lean proofs establish the exact six-lineage counts, the analytic reference bound and the score gap under the coupling inequalities. The manuscript derives the couplings from the DLCoal generative model and applies the strong law.
