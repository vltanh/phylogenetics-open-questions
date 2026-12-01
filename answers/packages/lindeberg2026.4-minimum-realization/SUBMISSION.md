# Standalone Palomar source

The package root contains the TeX, PDF, algorithms, LICENSE and pinned Lean project. Source metadata and the comparator are under `lean/palomar/MinimumRealization/`. Build from `lean/` with `lake build` when compilation is scheduled. The Lean toolchain and Mathlib revisions are recorded in `lean/lean-toolchain` and `lean/lake-manifest.json`.

The Challenge includes all model definitions and asks for seven targets. The Solution links them to the corresponding declarations in `MinimumRealization.Results`. Each library target currently has a proof hole. The source package is prepared for Palomar and has not been submitted to its registry.
