# Local verification for spin.3

The independent configurations are `lean/palomar/SBDSpan/comparator.json` and `lean/palomar/ATRSpan/comparator.json`. Each names the corresponding Challenge and Solution. The toolchain and the dependency revisions are pinned under `lean/`.

```sh
python checks/check_package.py
python checks/build_submission.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
```

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
