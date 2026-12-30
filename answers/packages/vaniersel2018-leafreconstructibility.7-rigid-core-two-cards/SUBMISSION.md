# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/RigidCoreTwoCards/comparator.json`

Lean proves rigid-core reconstruction, pairing and orbit identities, the internal relabelling action, distinct placement counts and limiting frequency statements for finite graph representatives. The fixed-leaf limit requires the base placements and asymptotically matching counts. Given the bounds on exceptional counts, total counts and generator ratios, the joint limit proves that the fraction of representatives satisfying a chosen predicate or having a determining pair tends to one. The application takes that predicate to be decomposability. Blob membership, validity of the single-card alternatives as networks, list and cherry counts, random graph inputs and the bounded-reticulation case use the manuscript arguments.
