# DistortionWeights

Standalone Lean and Palomar source for the fixed distortion weighting paper. Toolchain and Mathlib commit are pinned by the included project files.

The Challenge lists six statements. The Solution proves them from the library. Run the pinned project with `lake build` and compare the targets with `lake env lake comparator --config=palomar/DistortionWeights/comparator.json`. The statement audit in `docs/REPORT.md` describes the formal scope.
