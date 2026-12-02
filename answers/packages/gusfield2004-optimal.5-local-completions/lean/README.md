# Draft Lean source

The Lean draft uses a normalized all-zero root and complete matrices satisfying Song's criterion. It gives exact statements about possible conflicts, independent feasibility and cost, removal of dominated row types and compression of adjacent identical column runs. The paper invokes established complete-data equivalences and a network constructor. Their graph-theoretic proofs, the arithmetic-time bound and the optional perfect-phylogeny shortcut are outside these Lean targets. Lean compilation is deferred.

All seven declarations in [Main.lean](LocalCompletions/Main.lean) have unfinished proofs. The toolchain and Mathlib revision are pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. The standalone Palomar archive contains challenge and solution statements, metadata and comparator settings.
