# Draft Lean scope

| Manuscript claim | Target |
| --- | --- |
| Lemma 2, uniform conditional Fitch message bounds | hybrid_message_bounds |
| Theorem 1, expected score gap | expected_common_refinement_gap |
| Theorem 1, finite sample tail | common_refinement_tail |
| Corollary 3, unbounded rearrangement distance with common degree five | degree_five_unbounded_tbr |

The trees use finite simple graphs with a leaf-label embedding. A refinement is a quotient map with connected vertex fibers and unique edges crossing between adjacent fibers. Block equality uses an isomorphism of the fibers preserving the incident ports. The CFN weight is a product of edge transition probabilities times one half. This is the probability law from a uniformly rooted state. The finite independent-site law is a product of these weights.

A Fitch set is defined through constrained and unconstrained parsimony minima on the relevant side of a common edge. The TBR step is encoded by a common cut split whose two induced topologies agree. The gadget target excludes paths of every length below the displayed character gap.

All four proofs remain unfinished in the library and Challenge. The Solution references the corresponding library declarations. Compilation and Comparator were deferred.
