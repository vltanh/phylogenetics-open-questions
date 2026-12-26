# Theorem and verification audit

In the source convention the vertices are the plant, named leaves, binary tree vertices and unary indegree-two reticulations. The galled condition permits different reticulation cycles to overlap. Under the tree-child condition both parents of a reticulation are tree vertices. Their upward tree-only chains meet precisely when they admit a common tree ancestor joined to both by tree-only paths. The last common ancestor then gives two disjoint branches into the reticulation, including the case that a donor is itself this ancestor. The Lean predicate and the independent graph checker use this criterion.

| Target | Source and scope |
| --- | --- |
| `coefficient_count` | Chang–Fuchs–Yu Proposition 15 and Proposition 17(i), in the bivariate form of Fuchs–Yu Lemmas 3.1–3.2 |
| `sharp_bound` | Chang–Fuchs–Yu Lemma 19, including attainability at every positive leaf count |
| `fixed_equivalent` | Chang–Fuchs–Yu Theorem 24 at each fixed reticulation count |
| `total_equivalent` | Chang–Fuchs–Yu Theorem 6, summed over all ranks |

The coefficient implementation uses bivariate truncated polynomials. Each reticulation starts a child component, and every component owns a genuine leaf. Thus powers of index greater than the leaf count contribute zero. The stated cost is in integer arithmetic operations with binomial coefficients tabulated. Direct network counting canonically fixes the plant and leaf labels, leaving the other vertices free to permute. A degree sum forces exactly n+2k−1 internal vertices besides the plant in a binary network.

The factorial-normalized coefficient evaluation reproduces the published totals. An exhaustive acyclic adjacency-matrix enumeration agrees with the individual rank cells through four leaves. It weighs each topological numbering by the reciprocal of the number of its internal linear extensions. A leaf-fixing automorphism fixes every vertex because each vertex has a path to a leaf in which every step enters a vertex of indegree one.

## Lean scope

The graph bound assigns each nonleaf a child of indegree one. Distinct parents have distinct chosen children. These children and the reticulations are disjoint and exclude the plant, which gives the strict bound on the reticulation count. This argument uses the tree-child condition directly. The coefficient bound follows by induction on the power because every component contributes a positive number of leaves. Together they give the graph and coefficient equality for ranks at least the leaf count.

The default Lake target contains the verified bounds and their definitions. The axiom audit checks every declaration in that target. The feasible-rank formula, sharpness construction and asymptotics remain proof obligations in the draft Lean target.
