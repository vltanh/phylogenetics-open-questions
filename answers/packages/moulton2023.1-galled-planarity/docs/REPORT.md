# Scope and interpretation

[Moulton and Wu, Section 6](https://doi.org/10.1109/TCBB.2022.3185670) ask for planarity results in galled and tree-based classes and for specialized drawing algorithms. The graph-indexed family has ordinary leaves and permits high degrees among the donors and at the root. The criterion of [Liu, Wu and Yu](https://arxiv.org/abs/2609.28597v2) treats binary galled networks with a unary root stem. The [terminal completion](https://arxiv.org/abs/2603.16657v1) uses a fresh vertex. Joining leaves to the original root is a different test.

## Grid drawing

In [GridDefs](../lean/GalledPlanarity/GridDefs.lean), a row is an injective ranking of the source vertices below the cardinality of that set. Each interval in `spans` comes from one edge. With a simple graph and an injective ranking it determines that edge uniquely. Each half of `roof` is a straight segment to a common apex. A point of `aboveBase` belongs either to the parent segments above the donor row or to the private leaf segment from the apex. The inequality for strict containment checks even an interval with one shared endpoint. An alternating pair must cross by continuity. The donor leaves start at the baseline and stay below all nonincident segments whose spans they meet. A root spoke omits only the root itself.

The predicate `clearRow` excludes collisions between distinct intervals and handles donor leaves and spokes. The two halves of one roof meet only at their common peak. Its own private arc has greater height except at the peak. At height zero the common endpoint is the donor, and below the baseline the only possible common endpoint is the root. The paper gives this incidence interpretation, the correspondence with a one-page embedding, and the grid and time bounds. The executable finds the order using NetworkX and sorts its source edges. Given an order, the coordinate pass needs no sort of the intervals.

## Network operations

The graph proofs use finite sets of arcs, directed reachability and connected branch sets. Acyclicity and temporal compatibility use distinct rank assignments. A private-leaf expansion preserves the degree pair of each original vertex. A path avoiding the arc from a midpoint to its original child can only start by visiting a private sink. The remaining inserted arcs enter vertices with unique parents. Every original nonsink retains an indegree-one child, which ensures the support tree retains exactly the leaves.

Lean verifies the graph-indexed family, cone minor, support tree, collision criterion for the grid segments, real coordinate bounds, private-leaf minor, rootedness, normality, temporal assignment, support and binary preservation. The paper identifies the segments with graph arcs, derives the order from an embedding, and proves the topological planarity equivalences, binary refinement, integral coordinates, runtime, treewidth and genus claims.

[Direct checks](../checks/verify.py) compare the classifications against graph planarity and test support trees, galls and temporal assignments. [Independent checks](../checks/review.py) compare cyclic orders with the embedding test, test segment pairs by integer orientations and recover connected branch sets of the binary refinement.
