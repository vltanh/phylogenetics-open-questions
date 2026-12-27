# Palomar validation handoff

The pinned full build, all 31 original target axiom audits and both Lean and NanoDa Comparator kernels pass. The complete audit in `lean/scripts/FullAudit.lean` covers 512 library and independent Solution declarations, finding only `propext`, `Quot.sound` and `Classical.choice`. The package is prepared; no external submission or acceptance is claimed.

- Question: `spin.2` — **Claimed theoretical resolution**, for arbitrary finite taxon counts under the stated iid linear-symmetry model.
- Project directory: `drafts/spin.2-sparse-orbit-inference/lean`.
- Challenge: `palomar/SparseSPIn/Challenge.lean`.
- Solution: `palomar/SparseSPIn/Solution.lean`.
- Comparator: `palomar/SparseSPIn/comparator.json` (31 targets).
- Metadata: `palomar/SparseSPIn/formalization.yaml` (v0.4).
- Toolchain: Lean `v4.37.0-rc1`.
- Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Local source and exact checks

```sh
python checks/verify.py
python checks/independent_ssm.py
python checks/selector_verify.py
python checks/sync_targets.py --check
python checks/build_submission.py --check
```

## Executed formal validation

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/FullAudit.lean
lake env lake comparator --config=palomar/SparseSPIn/comparator.json
```

Both Comparator kernels accepted all 31 original targets. The complete audit checks all imported library and independent Solution declarations and permits only the three standard dependencies.

Challenge and Solution import only Mathlib and copy the same complete source context. Solution replays all source proofs; Challenge removes only the 31 configured target proofs and retains the 35 supporting proofs. `sync_targets.py --check` verifies deterministic source correspondence without itself invoking Lean. The build, actual dependency audits and independent kernel checks were executed separately.


`submission.zip` contains package files at their relative paths, so extracting
it into a directory makes `lean/` the project root. `MANIFEST.sha256` hashes all
payload files except the manifest and archive/checksum themselves.
