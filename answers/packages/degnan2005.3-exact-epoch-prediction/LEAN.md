# Lean and Palomar source

Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. The pinned build and axiom audit passed. All eight Solution targets passed Comparator with Lean, NanoDa and con-ron. Only the independent Challenge contains intentional proof placeholders.

- Theorem 1 uses a finite forest state interface, bounded lineage counts and positive cutoff rates. The allowed transition rates decrease the number of lineages. The total rate includes killed events. The targets state the race partition, epoch first-event equation, mass conservation with killed mass, and the root first-event equation with no cutoff.
- The finite component posterior target states normalization when its marginal likelihood is positive.
- Theorem 2 gives the mismatch variance identity for a finitely supported species-history law when the two loci have the same conditional topology law. Triplet sums follow by instantiating the identity on each induced triplet. The general continuous-prior expectation identities are in the manuscript.
- Theorem 3's targets verify row normalization for reachable mark counts and the two disagreement formulas under the stated conditional triplet shape and uniform marginal. The library also defines the three-state weighted epoch recursion. Its correctness, the species-rank projection, Laplace transform, complexity and connection of the abstract rates to the concrete multispecies coalescent are manuscript arguments. The Python checks exercise concrete ranked histories and gene forests.

The Challenge, Solution, Comparator manifest and formalization metadata are in `lean/palomar/EpochPrediction`. The standalone archive includes the project root under `lean/`, the original paper and exact rational checks.
