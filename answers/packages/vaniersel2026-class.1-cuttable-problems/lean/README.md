# CuttableRoot Lean draft

The pinned project needs Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The tools and dependency revisions are fixed by `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

`CuttableRoot/Defs.lean` contains the graph, bridge, cyclic-port, orientation and subdivision definitions. The matching Challenge and Solution interfaces are in `palomar/CuttableRoot/`. The four statements correspond to the acyclic order lemma in the proof of Theorem 1, the existence statement of Theorem 1, the published support-tree conclusion in Section 3, and the display-preservation equivalence in Theorem 4. The manuscript handles time bounds, reductions, and the proof that padding is q-cuttable.

The four Solution targets each have a `sorry`, mirrored in the Challenge module. Lean, Comparator and NanoDa checks were deferred. The draft does not constitute machine verification.
