# Persistent maximal degradation from a fixed GTM guide

A fixed guide can force every nontrivial split to be wrong at every positive iteration of GTM, even from the true starting tree with exact subset trees. For $n=4k$ and $k\ge3$, the block orders $ABCD$ and $BDAC$ give normalized Robinson–Foulds error one under centroid decomposition with subset bound $k$. With two blocks the sharp maximum is $n-4$ missing splits. The exact error is the sum of the two attachment-edge distances.

The construction attains the absolute worst-case normalized error for arbitrarily large trees and every positive iteration, independently of optimizer ties. It concerns exact subset estimation and a fixed guide. It makes no distributional claim about random guides or noisy constraints.

[Question source](https://doi.org/10.1186/s12864-020-6605-1) · [Draft](../../../answers/packages/smirnov2020.2-guide-degradation/docs/paper.pdf) · [Proof map](../../../answers/packages/smirnov2020.2-guide-degradation/lean/palomar/GuideDegradation/statement-map.json) · [Graph check](../../../answers/packages/smirnov2020.2-guide-degradation/checks/verify.py)
