# Scope and verification

Section 5, item 4 of van Iersel et al. asks to generate all level-two networks consistent with a dense triplet input. Section 2 limits nontrivial biconnected components to those with at least three outgoing arcs. A triplet is consistent with the network when some switching displays it. An embedding of a triplet uses at most one incoming arc at each reticulation, so its incoming-arc choices extend to a switching of the whole network. A triplet displayed by a switching has the corresponding embedding in the network. [Source paper](https://doi.org/10.1109/TCBB.2009.22)

The manuscript counts the reduced labelled network classes at each fixed level cap, including nested blobs, and enumerates them with polynomial delay. Optional forbidden resolutions are tested for absence in all switchings. Reverse topological pruning identifies home sets from restricted dense profiles, and adjacent tree clusters bound the possible arc-side suffixes. The side recurrence checks a signed observation at its first occupied group unless all its taxa fall in one child. The generator orbit rule chooses one side assignment per labelled network. Cumulative counts support indexed access and uniform sampling.

The finite tests compare dense four-leaf inputs with an exhaustive level-one enumeration, signed three-leaf queries with a direct level-two DAG enumeration, and signed five-leaf queries with the exhaustive switching catalogue. Decoding and independent graph canonicalization check observations and uniqueness. For the caterpillar profile, require `bc|a` for every `a < b < c`. The first, middle, and final ranks on the five-, six-, and seven-leaf versions are checked without iterating through their families.

## Lean scope

| Proved target | Manuscript claim |
| --- | --- |
| `laminar` | A dense profile has nested or disjoint SN-sets. |
| `sn_count` | The SN-set family on a nonempty taxon set has size at most twice the number of taxa, including the empty set. |
| `home_choice_bound` | Successive choices of an SN-set on the remaining taxa have the bound of Lemma 2. |
| `side_candidates` | Nested SN-set differences have the quadratic bound of Lemma 3. |

The cardinality proof orders proper clusters by inclusion. Their maximal members are disjoint, and the cardinality bound follows by induction below those children. The candidate bounds count each possible home choice or pair of nested SN-sets. The home-choice definition recurses on the number of remaining reticulations.

The `home_localization`, `side_localization`, and `polynomial_rank_access` declarations have proof placeholders. The circuit statement expresses indexed graph decoding for a fixed input. The Python implementation and the manuscript supply the uniform preprocessing and enumeration algorithm.

The package builds with `leanprover/lean4:v4.37.0-rc1` and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. From the Lean directory, run `lake env lean scripts/AuditSNCounts.lean` for the transitive axiom audit. The [scoped comparator](../lean/palomar/DenseEnumeration/comparator-sn-counts.json) checks the proved targets against the independent Challenge.
