# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

The ghost rule deletes a projected column if either member is a ghost. Positive directional opening increments are needed to distinguish every pair of memory states. The interleaving optimum takes fixed input profiles.

A continuation first probes the differing pair and orientation, so other pairs cannot compensate for its opening cost. For ordinary histories the last update times constrain reachable comparisons. The recurrence proves a lower bound over merge scripts and constructs an attaining interleaving, including within-profile costs.

Use `lake build` in `lean/`. The [comparison settings](lean/palomar/GhostMemory/comparator.json) specify the Challenge and Solution.

## Entry points

- Project directory: `lean/`
- Toolchain: `leanprover/lean4:v4.37.0-rc1`
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (`v4.37.0-rc1`)
- Challenge module: `GhostMemory.Challenge`
- Solution module: `GhostMemory.Solution`
- Comparator configuration: `lean/palomar/GhostMemory/comparator.json`
- v0.4 metadata: `lean/palomar/GhostMemory/formalization.yaml`
- Main paper: `docs/paper.pdf`
- Archive: `submission.zip`; checksum: `submission.sha256`

## Checks already executed

```bash
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/static_audit.py
python checks/package.py --check
```

The vendored metadata schema is the official `mathlib-initiative/formalization.yaml` v0.4 schema used for this audit. `checks/package.py` rebuilds an archive with fixed ZIP timestamps and an exact payload manifest.
