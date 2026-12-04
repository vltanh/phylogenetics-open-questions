# Standalone Palomar source

Extract `submission.zip`. The project directory is `lean/`. The toolchain pins Lean v4.37.0-rc1. The Lake configuration pins Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, and the manifest pins transitive dependencies.

Challenge and Solution have the same seven target statements. Solution delegates to the library proof drafts. The targets cover shared-pair decomposition, symmetry and column order, the shuffle counts, the subsequence recurrence, and both local and global optimality. Build and Comparator are pending. [Formalization metadata](lean/palomar/HotNoisyCore/formalization.yaml)

Run `python checks/package.py --check` to verify archive bytes and statement mapping.
