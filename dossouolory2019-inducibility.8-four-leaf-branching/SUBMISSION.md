# Palomar submission checklist

**Mathematical status: Claimed. Formal status: source-reviewed, uncompiled draft.**

Project path:
`dossouolory2019-inducibility.8-four-leaf-branching/lean`

Metadata:
`palomar/FourLeaf/formalization.yaml`

Comparator configuration:
`palomar/FourLeaf/comparator.json`

The package has sixteen exact targets, including all three inducibility theorems,
two finite bounds, primitive allocation identity, local quartics and equality
constraints, additive deficit, exact complete-tree counts, and ordinary limits.
The Challenge is independent of the proof library; the Solution has the same
statements and definitions by source synchronization.

Before any external submission, execute the following gates in `lean/`:

1. `python3 scripts/sync_targets.py --check`
2. `lake exe cache get` and `lake build`
3. `lake env lean scripts/Audit.lean`
4. `lake env lake comparator --config=palomar/FourLeaf/comparator.json`
5. Validate `formalization.yaml` against the official v0.4 schema.

Review the reported axioms against the permitted set `propext`, `Quot.sound`,
`Classical.choice`. Challenge holes are intentional; library and Solution holes
are not permitted. If elaboration needs repairs, rerun the source synchronization
and compare the manuscript's theorem map before submission.

No build, kernel audit, Comparator, NanoDa run, external submission, registry
acceptance, or independent peer review is asserted by this draft package.
