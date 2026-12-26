# Draft Lean source

The draft defines the marked occurrence graph via strict thread arcs, separate equality arcs by fragment identifier and token-carrying walks. Natural ranks order the exact quotient columns; each literal node pairs its rank with its letter. Theorems state the SCC obstruction, exhaustive local branching condition, unit-fragment cut characterization, score gain, termination bound and local optimality. Complexity and the reference implementation are documented in the paper. Lean compilation is deferred.

All nine declarations in [Main.lean](FragmentRepair/Main.lean) have unfinished proofs. The toolchain and Mathlib revision are pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. The standalone Palomar source archive includes matching challenge and solution statements, metadata and comparator modules.
