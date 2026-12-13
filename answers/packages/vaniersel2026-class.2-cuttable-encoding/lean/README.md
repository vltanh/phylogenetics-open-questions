# Lean and Palomar draft

The project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` in the toolchain and lockfiles. Definitions encode the labelled core obtained after removing leaves, the long port paths, the remaining forest, the eligibility rules, and the separate positively weighted network model.

The reconstruction targets concern eligible forest distances and uniqueness of the marked core. For distinct labels, the core distances equal the network leaf distances minus two. The collision target requires exactly $4\max(q,2)$ leaf labels and simultaneous agreement of displayed quartets and weighted shortest distances. The manuscript covers complexity and the low-level classification. The Lean proof bodies contain placeholders.
