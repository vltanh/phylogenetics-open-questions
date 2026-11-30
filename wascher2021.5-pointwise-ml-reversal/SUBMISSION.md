# Palomar submission package

**Status: Partial.** The fixed-candidate finite-sample comparison is resolved by the supplied risk-crossing construction; the original nuisance-profiled comparison remains open here. See [STATUS.md](STATUS.md).

This is a prepared submission package, not a submitted or accepted result. The question is `wascher2021.5`; the result is explicitly partial and concerns fixed candidates with fully specified nuisance parameters.

## Entry points

- `lean/palomar/PointwiseML/Challenge.lean`: independent statements, importing only Mathlib and copied definitions.
- `lean/palomar/PointwiseML/Solution.lean`: supplies all 48 targets from the proof library.
- `lean/palomar/PointwiseML/comparator.json`: module names, target names, permitted foundational axioms, and NanoDa setting.
- `lean/palomar/PointwiseML/formalization.yaml`: schema v0.4 metadata with sources, attribution, exact scope, and validation status.
- `lean/lakefile.toml`, `lean/lake-manifest.json`, and `lean/lean-toolchain`: pinned dependencies and targets.
- `docs/paper.tex`, `docs/paper.pdf`, and `docs/FORMAL_SCOPE.md`: mathematical manuscript and fidelity ledger.

## Completed checks

The supplied proof source and Solution have no admissions or custom axioms. Every Challenge target signature is extracted from the corresponding proved source declaration, while its copied definitions are checked byte-for-byte. The source was inspected against the pinned Mathlib APIs. The independent exact and numerical checks are recorded under `checks/`.

The manuscript states the generative MSC/tree interpretation at the formal boundary. No final risk reversal is inserted as an axiom. The last arithmetic target has explicit sequence-risk-bound premises; separate pruning, integration, finite-product, and event-to-risk declarations supply the analytic steps used in the paper. A graph-based construction of the full MSC law is outside this draft.

## Pending validation

Per the task instruction, Lean compilation was not run. Kernel checking, runtime `#print axioms` inspection, Comparator, NanoDa, and actual Palomar submission remain pending. The allowed foundational axioms are `propext`, `Quot.sound`, and `Classical.choice`; this list is a permission setting, not a measured dependency report.

`lean/scripts/Audit.lean` supplies inspection commands for a future compiled validation. Intentional `sorry` placeholders occur only in the independent Challenge. They are not counted as gaps in the Solution or proof library.

## Reproducible preparation

```sh
python lean/scripts/sync_targets.py --check
python checks/verify.py
python checks/independent_msc_support.py
python checks/package_submission.py
python checks/package_submission.py --check
```

The packaging script creates a deterministic `submission.zip`, an archive checksum, and a per-file SHA-256 manifest. The archive contains one question directory and its complete paper, source, configuration, evidence, and dependency lockfiles. It omits local build products and cached dependencies. It does not compile Lean or contact Palomar.
