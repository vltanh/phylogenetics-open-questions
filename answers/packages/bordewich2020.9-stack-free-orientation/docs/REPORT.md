# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

Lean proves that the generated network has valid incidences and admits an ordinary orientation, and that stack-free orientation is equivalent to satisfiability with either root policy. The reduction uses cyclic lists of occurrences and port incidences with rank certificates. The cut bounds, example families and exact table recurrence use finite edge sets. The paper gives the translations between encodings, the starting complexity of 3-SAT, the decomposition algorithm reference and the time analysis. The freely chosen root edge and unspecified reticulation set are exactly the decision problem of Dagstuhl item 7 for binary stack-free networks. Theorem 9 gives NP-completeness even on orientable inputs, so polynomial recognition is equivalent to P = NP. The prescribed-edge result uses the same construction.

## Argument

A minimum rank forces entry into an intact copy. Local indegree inequalities propagate through the triangles and variable cycles. Explicit ranks witness the converse. Separate Lean proofs telescope the cut weights, construct the path decomposition, certify the strip after any vertex deletion, glue ordered states, count each edge at its owner and recover compatible choices from the exact table.

## Proof guide

[Definitions](../lean/StackOrientation/Defs.lean) specifies the graph, table, occurrence and port models. The independent [Challenge](../lean/palomar/StackOrientation/Challenge.lean) states the targets. Its placeholders are excluded from the [Solution](../lean/palomar/StackOrientation/Solution.lean) dependency graph.

- [Ports](../lean/StackOrientation/Ports.lean) checks distinct sockets, return incidences and connectivity. [Wiring](../lean/StackOrientation/Wiring.lean) supplies ranks when stacks are permitted.
- [Gates](../lean/StackOrientation/Gates.lean) proves the local forcing rules. [Template](../lean/StackOrientation/Template.lean) derives a consistent assignment. [Design](../lean/StackOrientation/Design.lean) and [Sat](../lean/StackOrientation/Sat.lean) construct ranks. [Join](../lean/StackOrientation/Join.lean) connects the local conditions to root subdivision and handles the arbitrary root.
- [Cut](../lean/StackOrientation/Cut.lean) sums incoming weight minus outgoing weight on the complement of a prefix. This equals the outgoing flux of the prefix used in the paper. [Path](../lean/StackOrientation/Path.lean) contracts the subdivision in the bags.
- [Sharp](../lean/StackOrientation/Sharp.lean) implements the heap construction. [Level](../lean/StackOrientation/Level.lean) proves the strip is biconnected on its core and bounds every induced cycle rank.
- [Blend](../lean/StackOrientation/Blend.lean) amalgamates ordered lists by interleaving private vertices between consecutive shared vertices. [Count](../lean/StackOrientation/Count.lean) relates stack counts to edge ownership. [Table](../lean/StackOrientation/Table.lean) proves the exact-cost recurrence and [Space](../lean/StackOrientation/Space.lean) bounds the state set.

## Independent executable checks

The small-graph oracle enumerates edge directions and predecessor-closed sets on connected binary inputs through eight vertices. It compares the minimum at each possible root edge and checks the sharper inequality for every feasible prefix. Separate tests cover two-leaf strips and leafless pendant obstructions.

The reduction test ignores the internal roles of generated vertices when building its solver constraints. A selected edge contributes a new root parent at both endpoints. All other edges are directed by strict rank comparisons. Exhaustive assignments give the expected satisfiability result for formulas with repeated literals, conflicting unit clauses, mixed signs and an unsatisfiable family containing every sign pattern. The test checks ordinary orientation witnesses as well as stack-free ones.
