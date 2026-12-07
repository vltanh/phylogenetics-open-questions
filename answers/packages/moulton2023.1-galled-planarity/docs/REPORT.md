# Mathematical and formal verification scope

Theorem 4.1 of Moulton and Wu gives outerplanarity at level one, upward planarity at level two, and planarity at level three. Section 6 asks about galled and tree-based families without these level restrictions. Its second question returns leaves to the original root. Terminal planarity uses a drawing with all terminals in one face. [Published source](https://doi.org/10.1109/TCBB.2022.3185670)

The setup in Section 2.2 of Liu, Wu and Yu uses binary internal vertices, ordinary leaves, and a unary source. Theorem 3 gives the planar and upward equivalence for that galled class. Theorems 4 to 6 give outerplanar obstructions, and Theorems 8 to 10 give terminal obstructions. Miyaji et al. characterize terminal planarity in a broader model through its completion using a fresh vertex and through forbidden cut-labelled structures. [Liu, Wu and Yu v2](https://arxiv.org/abs/2609.28597v2) · [Miyaji et al. v1](https://arxiv.org/abs/2603.16657v1)

## Mathematical scope

Deleting private leaves and suppressing edge reticulations gives the source cone. The rotation at the apex in a plane cone embedding yields a cyclic vertex order with no alternating edges. Nested and separated semicircles have disjoint interiors, and the explicit rational tick length fits the available clearance at the donors and reticulation apices. The paper gives a linear-time construction from a plane embedding. The example implementation uses NetworkX planarity and sorts edge lists.

The return augmentation suppresses to the cone of the full source subdivision, with duplicate root attachments removable by parallel paths. A noncactus block has a theta, and one subdivision of every edge makes each of its strands long enough to contain a subdivision of $K_{2,3}$. For the terminal predicate every nonroot core vertex has a private leaf, so all core vertices share the terminal face. A source cycle forces a $K_4$ minor in the cone, and a degree-three vertex forces a $K_{2,3}$ minor. A disjoint union of paths admits the outer fan drawing.

In the binary refinement, the ordering of attachment ranks gives a common time to both parents of each edge reticulation. Contracting the backbone and donor spines gives the cone minor. In the private-leaf expansion, subdivision preserves ordinary and upward planarity. A private twig places each subdivision midpoint on the chosen terminal face. Removing the twigs puts both subdivided segments and both original endpoints onto that face. This reduces the terminal and outer predicates of the expanded graph to the cactus criterion for the source.

`checks/verify.py` compares the claims with direct graph-planarity tests and checks support trees, temporal assignments and galls. `checks/review.py` enumerates cyclic orders independently of the planarity test, certifies rational twig clearances, and reconstructs connected branch sets for the binary cone minors.

## Lean scope

`family_classes` proves the exact graph-indexed family-membership statement from the frozen formalization. An integer rank proves acyclicity and shortcut exclusion. Direct arcs establish the root, sinks, tree-child witnesses and galls. Choosing one parent per nonroot vertex retains a support tree because each original internal vertex has a child of indegree one. The proof of temporal assignment uses the two distinct reticulation parents and singleton indegrees at ordinary heads.

`cone_minor` proves the minor statement for the graph-indexed nonbinary construction. `padded_minor` gives an explicit contraction for the private-leaf expansion. `padded_acyclic` checks that a directed rank extends through subdivision. The binary refinement class and cone result, all planarity equivalences, the geometric drawing and the genus, width and runtime arguments are mathematical results in the manuscript.
