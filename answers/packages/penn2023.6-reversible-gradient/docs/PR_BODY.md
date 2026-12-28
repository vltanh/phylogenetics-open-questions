## Claimed: a reversible O(n³)-time, O(n²)-space GradME full gradient

Addresses `penn2023.6` by providing an explicit objective-and-full-gradient evaluator that
reconstructs every previous matrix during the reverse sweep. The inverse denominator lies
in `[1/2,1]` on every valid row, including zero weights and one-hot vertices. The package
contains one question directory, the paper, 30 matching Lean theorem targets,
exact executable checks, and a pinned Palomar archive.

**Already answered in prior work:** cubic gradient arithmetic follows from standard reverse
AD and is already implicit in the original authors' `jax.value_and_grad` implementation.
Current Phylo2Vec still uses it. We explicitly credit this; the claimed contribution is the
specialized inverse, full adjoint, boundary treatment, and quadratic storage guarantee.
A 286-PR/307-head repository audit found no previous `penn2023.6` attempt; `penn2023.5` was
excluded because it already appears in PR #18. Source/code revisions and search limits are
recorded in the directory.

Validation: 110 exact forward-differential cases, 330 arbitrary directions, 60 coordinate
partials, 18 normalization checks, plus an independent raw-graph enumeration of 35,478 trees
in 42 cases and 462 tangent-gradient entries. Static paper/proof/Challenge/Solution alignment,
metadata schema, archive hashes, and rendered PDF layout were checked.

**Formal status:** all 30 targets passed the pinned build, axiom inspection, and local
Comparator with the default Lean kernel. NanoDa was unavailable locally. The tree-to-recurrence
step is credited to Penn et al. and the machine-cost analysis remains in the manuscript.

The gradient is for the source recurrence's polynomial extension; normalized and feasible
tangent derivatives agree with tree expectation. Numerical stability, optimized accelerator
performance, faster-than-cubic evaluation, and global optimization remain open.
