# Local verification handoff

The Lean project is in [lean](lean). The toolchain is `leanprover/lean4:v4.37.0-rc1` with Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

| Artifact | Path |
| --- | --- |
| Target statements | [Challenge](lean/palomar/FourCycleCalibration/Challenge.lean) |
| Proof wrappers | [Solution](lean/palomar/FourCycleCalibration/Solution.lean) |
| Comparator | [Configuration](lean/palomar/FourCycleCalibration/comparator.json) |
| Project metadata | [formalization.yaml](lean/palomar/FourCycleCalibration/formalization.yaml) |
| Theorem correspondence | [Proof map](docs/FORMALIZATION.md) |
| Build and replay | [Verification](VERIFICATION.md) |

The Challenge imports the definitions through `FourCycleCalibration.GlobalDefs`. The Solution imports the library through `FourCycleCalibration.Main`. Run `python3 lean/scripts/sync_targets.py --check` from the package directory to verify the generated entry points and audit without changing them.
