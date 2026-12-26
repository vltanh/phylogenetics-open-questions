# Standalone formalization package

The [formal scope](docs/FORMAL_SCOPE.md) identifies the fixed-candidate setting, MSC model interpretation and sequence-risk hypotheses.

- [Challenge](lean/palomar/PointwiseML/Challenge.lean) and [Solution](lean/palomar/PointwiseML/Solution.lean)
- [Comparator configuration](lean/palomar/PointwiseML/comparator.json) and [formalization metadata](lean/palomar/PointwiseML/formalization.yaml)
- [Manuscript](docs/paper.pdf) and [LaTeX source](docs/paper.tex)

The pinned project builds. Comparator accepts the Solution with Lean, NanoDa and verified Con-Ron. The project axiom audit permits `propext`, `Quot.sound` and `Classical.choice`.

## Reproducible preparation

```sh
python lean/scripts/sync_targets.py --check
python checks/verify.py
python checks/independent_msc_support.py
python checks/package_submission.py
python checks/package_submission.py --check
```

The packaging script creates a deterministic `submission.zip`, an archive checksum, and a per-file SHA-256 manifest. The archive contains one question directory and its complete paper, source, configuration, evidence, and dependency lockfiles. It omits local build products and cached dependencies.
