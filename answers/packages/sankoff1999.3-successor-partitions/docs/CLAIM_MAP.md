# Formal scope

| Manuscript claim | Lean declaration and scope |
| --- | --- |
| Theorem 1, inversion of normalized equality configurations | `SuccessorPartitions.inversion` proves exact inversion using the incidence-algebra Möbius function on finite set partitions. |
| Theorem 1, all homogeneous linear invariants from missing forest partitions | `SuccessorPartitions.forest_invariant_basis` works with the map from edge masks to leaf partitions and proves unique invariant coefficients, including when the hypothesis uses only strictly interior edge retentions. |
| Theorem 1, six-leaf dimension | `SuccessorPartitions.six_leaf_count` evaluates the stated Bell-minus-Fibonacci formula at six leaves. |
| Theorem 2, recursion for completed and root components | `SuccessorPartitions.subtree_recurrence` proves the grouped weight identity for each child attachment. |
| Theorem 3, path suppression | `SuccessorPartitions.path_composition` proves composition of equal-input matrices at a positive alphabet size. |
| Theorem 3, induced quartet response | `SuccessorPartitions.quartet_contrast` uses the edge masks of the three explicit binary quartet shapes and proves the exact matching response for arbitrary edge retentions. |
| Theorem 3, mixtures | `SuccessorPartitions.quartet_positive_mixture` proves the unique positive response for a finite weighted mixture under the stated positivity hypothesis. |

The manuscript gives the product formula for the Möbius coefficients, identifies compatible partitions with disjoint block spans, cites the general binary forest count, justifies the probabilistic coordinate change and proves cherry reconstruction and its complexity. The checks validate the explicit coefficient formula and printed equation ranks on finite cases. The independent check obtains the quartet identities directly from the Markov transition law and compares the forest recursion with connected-component enumeration.
