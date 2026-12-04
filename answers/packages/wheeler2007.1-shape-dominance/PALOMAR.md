# Palomar source package

`submission.zip` is a standalone source archive. Its project root is `lean/` after extraction. `lean-toolchain` pins Lean v4.37.0-rc1 and the Lake configuration and manifest pin Mathlib and its dependencies. The Mathlib commit is `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The challenge and solution modules are under `lean/palomar/ShapeDominance/`. The challenge gives six target statements, and the solution delegates their proofs to the matching draft theorem declarations. [Metadata](lean/palomar/ShapeDominance/formalization.yaml) records the mapping and draft status. `python checks/package.py --check` verifies statement synchronization and the standalone archive. Compilation and Comparator are pending.
