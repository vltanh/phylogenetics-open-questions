# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

Lean proves the reduction from triples of signed literals to co-display by a binary tree-child network, output size bounds, path normalization and expansion, the cherry characterization, and the completion and stage criteria. The manuscript supplies the complexity analysis, invokes the NP-completeness of 3-SAT, and proves the greedy scheduling rule. The result concerns subset display by a rooted binary tree-child network on the original leaf set. The input has at least three trees and its size can grow. A fixed family size or an upper bound on reticulations would give a different question.

## Argument

Each continuing arc has a child of indegree one, so every switching retains it. Recording remaining arcs between paths and padding missing slots preserves every input. The reverse construction gives the network and both directions of the switching equivalence. Minimum labels recover the rows. Private odd stages and ordered singleton gaps recover an actual permutation. The reduction extracts ranks from the unique available positions in a copy clear of the root exceptions.

## From the graph to a switching

[Defs](../lean/CherryDeficit/Defs.lean) models directed graphs with vertex and arc sets. Roots, tree vertices, reticulations and leaves satisfy explicit degree conditions. [Balance](../lean/CherryDeficit/Balance.lean) shows that a switching reads every leaf exactly once. [Normalize](../lean/CherryDeficit/Normalize.lean) passes to a path diagram and [Expand](../lean/CherryDeficit/Expand.lean) constructs a graph from one. Branch order is immaterial because a fork in a read permits either ordering of the two children.

[Cover](../lean/CherryDeficit/Cover.lean) proves Theorem 1 by placing the slots for the second component at opposite ends of the root path. [Lineage](../lean/CherryDeficit/Lineage.lean) proves Lemma 2 for a fixed diagram. [Stage](../lean/CherryDeficit/Stage.lean) proves the permutation criterion of Lemma 3. [Mass](../lean/CherryDeficit/Mass.lean) and [Forced](../lean/CherryDeficit/Forced.lean) prove uniqueness of the orientation and the exact completion criterion of Theorem 4.

## Hardness

The entry point for Theorem 5 is `binary_reduction` in [Expand](../lean/CherryDeficit/Expand.lean). [Color](../lean/CherryDeficit/Color.lean) proves Lemma 6 with signed literals, fresh occurrence vertices and integer ranks. [Reduce](../lean/CherryDeficit/Reduce.lean) proves the diagram equivalence of Lemma 7. [Escape](../lean/CherryDeficit/Escape.lean) finds a copy unaffected by the component order. [Extract](../lean/CherryDeficit/Extract.lean) converts its forced slot positions to ranks. [Layout](../lean/CherryDeficit/Layout.lean) and [Fit](../lean/CherryDeficit/Fit.lean) give the reverse implication. [Size](../lean/CherryDeficit/Size.lean) bounds the output in terms of the number of indices. The paper counts arcs for the sharper bound.

The set of concrete trees in Lean has cardinality at least three. The base and the joined and apart tests for one index are distinct even after ignoring child order by the root and cherry argument of Section 5. Enumeration of the finite index set in Lean need not be executable. The construction works for any fixed enumeration, as illustrated by the integer indexing in [reduction.py](../checks/reduction.py).

## Finite checks

[verify.py](../checks/verify.py) compares the solver against explicit switchings of path diagrams on small taxon sets, tests the cherry construction by induced subgraphs and compares row feasibility against permutations. [gadgets.py](../checks/gadgets.py) checks colorings against topological orders, tests repeated literals and reconstructs the displayed trees from switching choices.
