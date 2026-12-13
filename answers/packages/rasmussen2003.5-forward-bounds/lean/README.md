# Draft Lean source

The finite profile stores normalized initial mass, next-emitter probabilities, emission rows and terminal probabilities after silent transitions are summarized. Theorems use real-valued Forward mass, repeat-aware edge and terminal factors, product ranking and a common stochastic-update stream. The Lean log-odds equivalence covers positive scores. The paper extends it to zero probabilities using extended log odds. The sparse silent-state runtime, continuity argument and empirical scope are presented in the paper. Lean compilation is deferred.

All nine declarations in [Main.lean](ForwardBounds/Main.lean) have unfinished proofs. The Lean toolchain and Mathlib revision are pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. The standalone Palomar source archive includes both challenge and solution statement drafts, metadata and comparator modules.
