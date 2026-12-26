# Local replay

The Challenge and Solution use separate modules for the finite laws, counting, window bounds and assembly. The configuration is `lean/palomar/GapShapes/comparator.json`.

```sh
python checks/verify_shapes.py
python checks/moment_verify.py
python lean/scripts/sync_interfaces.py --check
python checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
```

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
