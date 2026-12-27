# Persistent maximal degradation from a fixed GTM guide

A fixed guide can force every nontrivial split to be wrong at every positive iteration of GTM, even from the true starting tree with exact subset trees. For $n=4k$ and $k\ge3$, the block orders $ABCD$ and $BDAC$ give normalized Robinson–Foulds error one under centroid decomposition with subset bound $k$. With two blocks the sharp maximum is $n-4$ missing splits. The exact error is the sum of the two attachment-edge distances.

[Draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source papers](RESEARCH.md) · [Proof map](lean/palomar/GuideDegradation/statement-map.json)

## Why the error persists

The true caterpillar has the block order `A B C D`. The guide has order `B D A C` and keeps the labels in each block in the same order. Both trees decompose into the same blocks. GTM can join the exact constraints to give the guide, whose zero loss against itself forces the optimizer to return it.

Every nontrivial split of the true tree separates the first leaf of A from the last leaf of D. In the guide those leaves are consecutive, and only the cut `BD | AC` separates them. That cut is absent from the true tree.

The construction attains the absolute worst-case normalized error for arbitrarily large trees and every positive iteration, independently of optimizer ties. It concerns exact subset estimation and a fixed guide. It makes no distributional claim about random guides or noisy constraints.

## Verification

Lean verifies the finite split identities, restrictions and diameter for two blocks. For four ordered blocks it checks the segment sizes, centroid indices, prefix traces, absence of blending, disjoint internal splits and persistent maximal error. The optimizer model allows any candidate family with the binary size bound containing the admissible block concatenations. The graph interpretation of caterpillars, the pendant joins, the binary edge count and published GTM optimality are mathematical inputs outside Lean.

The [verification guide](VERIFICATION.md) gives the checks for the [Lean sources](lean/), the [graph calculation](checks/verify.py) and the [archive](submission.zip). The [Newick diagnostic](checks/merger.py) computes the two-block decomposition of the error. Run `python3 -B checks/merger.py --example 5 7` for an extremal pair.

[Proof interfaces and distribution](SUBMISSION.md)
