# DiscoCount

The pinned project uses Lean 4.37.0-rc1. `lake build` includes the proof library and the public interfaces. Run `lake env lean scripts/Audit.lean` to check that each Solution target exists and that the library and Solution use only the allowed axioms. The Challenge has deliberate placeholders and imports shared definitions.

Lean checks the copy-count moment identity and strict node increments for a nonempty taxon set, ratio convergence, linkage and error inequalities, half-edge formulas, exact filtered matrices and BME comparisons, the homogeneous perturbation estimates, and the multicopy coefficients, tail and strict quartet inequalities. The manuscript supplies the branching and coupling arguments, path and search geometry, interpretation of the masks, and correspondence to the mathematical algorithms.

`BranchingLaws` records conditional mean and product identities for the scaled processes. The proof of `survival_positive` needs a nonempty leaf type. An empty leaf type has no observable family, regardless of the root count. The strictly positive increment in `positive_internal_increment` requires positive expected squared change on the edge. These assumptions represent the tree Markov and observation conditions in the paper.

The finite distance calculations use `decide +kernel`. `BlockDefs` maps the paired units to their individual tips. `RareDefs` uses bit masks to compute surviving wings and the contributions for one or two copies at the end of the stem. The `clamp` flag selects the example with a minimum two-leaf distance of two. `mean` selects the within-family mean in place of the minimum. `Expansion` proves that the remainder estimates imply a strict wrong quartet.
