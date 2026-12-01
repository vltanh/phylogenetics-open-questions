# Theorem and verification audit

In the source convention the vertices are the plant, named leaves, binary tree vertices and unary indegree-two reticulations. The galled condition permits different reticulation cycles to overlap. Under the tree-child condition both parents of a reticulation are tree vertices. Their upward tree-only chains meet precisely when they admit a common tree ancestor joined to both by tree-only paths. The last common ancestor then gives two disjoint branches into the reticulation, including the case that a donor is itself this ancestor. The Lean predicate and the independent graph checker use this criterion.

| Target | Source and scope |
| --- | --- |
| `coefficient_count` | Chang–Fuchs–Yu Proposition 15 and Proposition 17(i), in the bivariate form of Fuchs–Yu Lemmas 3.1–3.2 |
| `sharp_bound` | Chang–Fuchs–Yu Lemma 19, including attainability at every positive leaf count |
| `fixed_equivalent` | Chang–Fuchs–Yu Theorem 24 at each fixed reticulation count |
| `total_equivalent` | Chang–Fuchs–Yu Theorem 6, summed over all ranks |

The coefficient implementation uses bivariate truncated polynomials. Each reticulation starts a child component, and every component owns a genuine leaf. Thus powers of index greater than the leaf count contribute zero. The stated cost is in integer arithmetic operations with binomial coefficients tabulated. Direct network counting canonically fixes the plant and leaf labels, leaving the other vertices free to permute. A degree sum forces exactly n+2k−1 internal vertices besides the plant in a binary network.

Tectonic produced the two-page PDF. PDF metadata and text extraction were checked. The factorial-normalized coefficient evaluation reproduced the ten published totals up to n=10. An exhaustive acyclic adjacency-matrix enumeration agreed on all ten rank cells through four leaves. The direct enumerator weighs each topological numbering by the reciprocal of the number of its internal linear extensions. Every binary tree-child graph is rigid under leaf-fixing isomorphism, since each home component has disjoint true labels and each ordinary child subtree has a true home label.

Four Palomar signatures match the library statements. Registry schema and static source checks passed. All four library proofs have explicit `sorry` holes, in addition to the four challenge placeholders. Lean compilation, proof checking, and comparator execution were deferred. The additional Gaussian and growing-rank results mentioned for context have no dedicated Lean target here.
