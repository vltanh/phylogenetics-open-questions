# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

Lean proves empirical and moment identities, an iid vector central limit theorem given matching Gaussian projections, weak-limit transformations including the drifting minimum, coalescent density comparisons, likelihood second-moment and testing bounds, and the finite-sample largest-frequency bound for independent labels. Density integration, construction of the Gaussian laws, triangular-array limits, stochastic remainders, recurrence, conditional bootstrap arguments, product likelihood identification and restriction to triples use the manuscript proofs. Independent loci, one sampled lineage per taxon, accurately observed rooted gene trees and a common constant population-size scale are assumed. The testing obstruction concerns topology and internal radius alone. Simultaneous inference on triples of larger trees concerns their restricted lines. Sampling theory for a full principal line in a larger tree space remains open.

## Argument

The optimized score is a sum minus a minimum at the origin. Its Gaussian contrast folds when two lines tie. The local shift enters the minimum alone. Comparing the concordant exponential terms bounds the one-locus density ratio. Integrating a nonnegative square gives the testing lower bound. For simultaneous confidence, an upward error of any empirical frequency or a downward error of a true maximizing frequency is controlled by the one-sided Hoeffding bound.

## Executable checks

[The test suite](../checks/verify.py) compares the formulas with metric projections and enumerates the bootstrap choices on small samples. Density quadrature splits at the internode length. The local star checks compare the shifted minimum with direct pair optimization. The confidence checks enumerate empirical label counts and verify coverage whenever the required one-sided inequalities hold. The tests include a long internode where cancellation in fourth moments affects ordinary floating-point evaluation.

[The source audit](../checks/package.py) compares the Solution, Challenge, library definitions, theorem signatures, metadata and dependency pins. Use the [reproduction commands](../README.md) to check the archive and Lean development.
