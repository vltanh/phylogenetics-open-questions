# Theorem and verification report

Chang and Fuchs ask for enumeration of general tree-child networks in the conclusion of their 2024 paper. Theorem 1 counts by leaf count, prescribed reticulation indegrees and allowed branching degrees. The number can be infinite with only a leaf count and a positive number of reticulations fixed because a single reticulation may have arbitrarily many different parents. An indegree bound or fixed total excess gives finite sums.

The generating function tracks distinct outgoing reticulation targets at each tree vertex. The acyclic matrix records their multiplicities per component. Its column indices order equal-degree reticulations temporarily. Each component has a nonempty set of home labels, so leaf-fixing automorphisms cannot permute components. Expanding every branching reticulation gives the unique separated graph from which it arose. Each nonroot nonleaf component root allows one independent edge contraction.

Theorem 2 locates the dominant singularity at fixed reticulation profile. It gives the leading constant and shows that all donors occur in the root home component with probability tending to one. Corollary 3 sums over the finitely many profiles of a fixed excess. Its relative probability estimate for exceptional indegrees uses the one-power gap between distinct profiles. Neither theorem is a uniform estimate in increasing excess. The separate equation (3) of Chang and Fuchs involves vertex-dependent weights and all counts of reticulations.

| Lean target | Scope |
| --- | --- |
| `coefficient_equation` | Marked local-tree recurrence with arbitrary allowed branching degrees including two |
| `exact_formula` | Exact rational-coefficient matrix sum for the labelled DAG count |
| `home_bound` | At least one home label per component |
| `fixed_profile` | Equivalent of the exact count for a fixed list of indegrees |
| `root_concentration` | Probability bound on at least one donor outside the root home |
| `rank_total` | Leading term summed over fixed excess |
| `binary_concentration` | Probability bound on reticulations of indegree greater than two |

The graph definition fixes the plant and leaf labels and minimizes an adjacency code under remaining vertex permutations. The contracted model is represented by its unique separated expansion. The finite enumeration bounds in the definitions follow from summing outdegree minus one at internal vertices: there are at most n+r−1 branching vertices in a graph with n leaves and excess r, plus at most k unary reticulations. The series implementation uses rational coefficients in the exponential leaf variable and ordinary mark variables. A local tree with n leaves and m marks has at most n−1 branching vertices and m unary donor vertices, so the finite height truncation reaches every required coefficient.

## Verification

Run `python checks/verify.py` from the package root to compare the rational component counter with exhaustive adjacency enumeration. The verifier enumerates separated, mixed and fully contracted DAGs independently of the component recurrence, including restrictions on permitted outdegrees.

The Lean and Mathlib pins are `leanprover/lean4:v4.36.0` and `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The complete draft elaborates with proof placeholders in the coefficient recurrence, the matrix count and the asymptotic statements.

The proof of `home_bound` follows nonreticulation children to a terminal leaf. Each such child has a unique incoming edge, so a terminal leaf cannot be shared by distinct home origins. The plant and every reticulation therefore require distinct leaf labels. The formal theorem derives the vanishing network count for profiles with as many reticulations as leaves or more, using the manuscript's simple directed graph model.

From the Lean project directory, `lake env lean scripts/AuditHomeBound.lean` checks the dependencies of the library theorem and its Solution wrapper. The [scoped comparator](../lean/palomar/MultifurcatingCounts/comparator-home-bound.json) matches the standalone Challenge statement and checks that proof independently. The finite arithmetic tests and the manuscript argument supply evidence for the remaining mathematical claims.
