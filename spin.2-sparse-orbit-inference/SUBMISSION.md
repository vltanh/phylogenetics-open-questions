# Palomar validation handoff

Status: prepared package; not submitted, accepted, kernel-verified, or reviewed
by Palomar. Lean source review and exact finite computations have been performed;
compilation was not requested and has not run.

- Question: `spin.2` — **Claimed theoretical resolution**, for arbitrary finite taxon counts under the stated iid linear-symmetry model.
- Project directory: `spin.2-sparse-orbit-inference/lean`.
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

## Validation still to run

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SparseSPIn/comparator.json
```

The last command requires the Comparator runner and its sandbox dependencies.
The configuration requests NanoDa and permits only Lean's usual standard
axioms. The prepared axiom command has not been executed. Metadata lists the
intended permitted standard axioms rather than an experimentally observed
transitive dependency inventory.

Only Challenge contains intentional theorem holes. Solution independently
copies the definitions and statement signatures, then proves them from the
implementation library. `sync_targets.py --check` verifies these copies exactly;
it is not a substitute for elaboration or kernel verification.

`submission.zip` contains package files at their relative paths, so extracting
it into a directory makes `lean/` the project root. `MANIFEST.sha256` hashes all
payload files except the manifest and archive/checksum themselves.
