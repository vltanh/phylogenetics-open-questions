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

## Checks performed

- Tectonic compiled the five-page PDF. PDF metadata and extracted text were checked.
- The component recurrence and independent exhaustive adjacency enumerator agreed on 50 counts. There were 13 unrestricted leaf-count/profile cases and six further cases for each allowed degree set {2} and {2,4}, each tested in the unary and mixed models. The direct enumerator builds mixed DAGs directly. It divides the occurrences of each unordered DAG by its number of internal topological orders. The first seven labelled hierarchy counts also matched.
- An independent research agent reviewed the home-component decomposition, division for equal-degree indices and branching-reticulation contraction argument.
- The registry metadata parser, static Lean source requirements and seven-way target-signature comparison passed. Each of the seven library theorems still has an explicit `sorry`. The seven challenge placeholders are separate. Lean compilation, the kernel proof check and the executable Palomar comparator were deferred.
