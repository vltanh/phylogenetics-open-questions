# Draft Lean and Palomar source

Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Lean and Comparator compilation were deferred. All eight Solution proofs remain unfinished. The definitions contain no proof placeholders or project axioms.

- Theorem 1 uses a finite forest state interface, bounded lineage counts and positive cutoff rates. The allowed transition rates decrease the number of lineages. The total rate includes killed events. The targets state the race partition, epoch first-event equation, mass conservation with killed mass, and the root first-event equation with no cutoff.
- The finite component posterior target states normalization when its marginal likelihood is positive.
- Theorem 2 gives the mismatch variance identity for a finitely supported species-history law. Triplet sums follow by instantiating the identity on each induced triplet. The general continuous-prior expectation identities are in the manuscript.
- Theorem 3 uses three mark states and specifies its weighted epoch recursion. Its targets give row normalization for reachable mark counts and the two disagreement formulas under the stated conditional triplet shape and uniform marginal. The species-rank projection, Laplace transform, complexity and connection of the abstract rates to the concrete multispecies coalescent remain manuscript arguments. The Python checks exercise concrete ranked histories and gene forests.

The Challenge, Solution, Comparator manifest and formalization metadata are in `lean/palomar/EpochPrediction`. The standalone archive includes the project root under `lean/`, the original paper and exact rational checks.
