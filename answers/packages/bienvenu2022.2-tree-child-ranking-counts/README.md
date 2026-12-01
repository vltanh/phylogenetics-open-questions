# Counting rankings of binary tree-child networks

Counting admissible rankings of an input binary tree-child network is **#P-complete under polynomial-time Turing reductions**. Hardness holds for rankable, normal, one-component networks, where each reticulation has a leaf as its sole child. For semi-binary networks there is a direct, linear-size parsimonious reduction from graph incidence-poset extension counting. [Paper](paper.pdf) · [LaTeX source](paper.tex)

Bienvenu, Lambert and Steel asked how many rankings a given tree-child network admits (catalogue question bienvenu2022.2). Zhang and Steel identified rankings with topological orders of the network’s event graph and gave a hook-length formula when that graph is a rooted tree. They left the complexity for separated tree-child networks open. This paper proves the binary and semi-binary hardness statements using Dittmer and Pak’s incidence-poset theorem. [Original question, §1.2](https://doi.org/10.1002/rsa.21048) · [Published event-graph reduction and complexity question](https://doi.org/10.1007/s11538-026-01606-6) · [Incidence-poset hardness](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v27i4p48)

## Construction and implications

For a prime p, replace each input event by a chain of p positions. Route each outgoing arc through a separate position and place its head at the first position of the target chain. The resulting DAG has at most two incoming and two outgoing arcs at every vertex. Realize each two-parent event by a pair of tree vertices with a shared reticulation, give the reticulation a private leaf, and route external arcs through its two parents. Ordinary one-parent events become binary tree vertices, with fresh leaves filling spare child positions.

The expanded order count is congruent to the original count modulo p. A mixed final group of p vertices consists of disjoint terminal chain segments, so its number of internal orderings is divisible by p. A final group equal to one entire chain represents the deletion of a maximal original event. Combining the residues recovers the original count exactly. The entire sequence of network queries is determined by the input graph before any oracle answers are read. If the original event graph has m vertices, each admitted binary oracle query has mp + 1 leaves and at most 1 + 4m[8(m + 2)]² vertices.

## Lean statements

- [End-to-end reduction](EndToEnd.lean) proves `NetworkRankings.binary_recovery`. For every pair of finite graph-vertex and graph-edge types, every two-endpoint map, and every labelling of the incidence events, executable Chinese remainder reconstruction from the literal vertex-ranking counts of the binary query networks gives the exact input incidence-order count.
- [Semi-binary construction](NetworkRankings.lean) and [ranking bijections](RankingBijection.lean) prove directed incidence, reticulation connectivity, rootedness, degree conditions and `vertex_count_equal` on literal network vertices.
- [Finite topological-order lists](OrderWords.lean), [prime cancellation](PrimeDeletion.lean), and the [literal chain construction](ModularBlowup.lean) prove `blowup_congruence`. The finite proof works with deletion operators over the field of residues. These operators commute while all original chains remain present. Their pth power retains exactly the whole-chain deletions.
- [Port choices and degrees](BlowupShape.lean), [order transport](WordTransport.lean), and [modular recovery](ModularRecovery.lean) verify the polynomial prime interval, bounded-degree queries and uniqueness and construction of the recovered count.
- [Binary realization](BinaryRealization.lean) checks the tree-child, one-component and normal properties against its actual arcs. It identifies the source definitions of events and genealogy on internal vertices. [Ordering words](OrderingWords.lean) proves the bijection between vertex rankings and literal topological-order lists. [Query bounds](QueryBounds.lean) proves rankability and the explicit numbers of leaves and upper bound on vertices.
- The [axiom audit](Audit.lean) checks the principal statements. The manuscript cites the input #P-completeness theorem. It gives the standard certificate proof of #P membership and the polynomial bit-cost analysis.

## Reproduce

The project uses Lean 4.37.0-rc1 and its pinned Mathlib revision. From this directory run

```sh
lake build
lake env lean Audit.lean
python3 verify.py
```

The [reference implementation](rankings.py) forms explicit networks, contracts their reticulation arcs, counts event orders by dynamic programming over order ideals, and executes the prime-chain reduction with a supplied ranking oracle. Its default oracle uses exact exponential-time enumeration. The [independent checker](verify.py) compares counts for all 76 labelled simple graphs through four vertices, 15 prime expansions, and five complete binary-oracle reconstructions. It checks degrees, acyclicity, the tree-child property, the private leaf below each reticulation, and absence of shortcut arcs in the tested networks.
