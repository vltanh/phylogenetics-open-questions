# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

Lean proves rigid-core reconstruction, pairing and orbit identities, the internal relabelling action, distinct placement counts and limiting frequency statements for finite graph representatives. The fixed-leaf limit requires the base placements and asymptotically matching counts. Given the bounds on exceptional counts, total counts and generator ratios, the joint limit proves that the fraction of representatives satisfying a chosen predicate or having a determining pair tends to one. The application takes that predicate to be decomposability. Blob membership, validity of the single-card alternatives as networks, list and cherry counts, random graph inputs and the bounded-reticulation case use the manuscript arguments. The binary result uses the uniform law on leaf-preserving classes in each nonempty stratum, with at least three leaves. It covers arbitrary mixtures of these laws escaping bounded size. Decomposable networks with at least five leaves use van Iersel and Moulton, Corollary 6.3. The manuscript makes no assertion for a uniform draw from an infinite set or for general nonbinary hosts.

## Argument

Equal card sizes force both parents to be suppressed or both retained. Rigidity forces the missing edge in the first case and excludes the second. Descent through labelled insertions distinguishes assignments, and the internal permutation orbits are precisely the leaf-preserving isomorphism classes. The limit proofs use a finite product of linear ratios and a bound by twice the reciprocal square root of the number of generator edges.

## Correspondence

The [main module](../lean/TwoCard/Main.lean) defines the representative families and limiting statements. `EveryPair` includes a competing simple graph on the original vertex set for each single card. For the cubic placements the competitor is a network because moving the parent to a spare edge preserves the unique blob and contracted star. The proof of the fixed-leaf theorem applies the count to these placements.

`network_action` acts on a family of supported graphs invariant under permutations of the internal vertices. `classOf` identifies orbits and `internal_iso` identifies isomorphisms fixing the surviving labels. The choice of a representative per orbit is mathematical input to `Stock`.

`joint_reconstruction` uses an arbitrary predicate for the decomposable case. Its frequency statement is about the union of this case with `HasPair`. The manuscript invokes Corollary 6.3 for the first case when there are at least five leaves. The graph arguments in `separated_reconstructs` handle the other case. The finite graph hypotheses include simple raw competitor cards, which follows from isomorphism to simple target cards.
