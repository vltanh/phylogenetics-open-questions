# Genetic tree estimation by quartet amalgamation

Under the WERN 2023 quartet support guarantee for vertex-disjoint cycles of length at least six, consistency depends on the amalgamation rule. On an eleven-leaf network, the probability that the 2014 Quartet FM rule with score $s-v$ returns a tree extendible to the true unmarked network tends to zero for every legal choice of ties. A polynomial-time selector using only the distinct quartet set consistently recovers the unrooted genetic tree and paired contact locations. It attains maximum quartet support on the exact input.

Warnow, Evans and Nakhleh leave the amalgamation rule open. The example disproves a general guarantee even when duplicate quartets in recursive calls are collapsed. The direct selector gives a consistent implementation. These claims concern unweighted QTC sets and contact addition preserving the inferred tree. The behavior of specific ASTRAL and Quartets MaxCut implementations and estimators using character frequencies is separate.

[Paper](../../../answers/packages/warnow2023.2-quartet-maximizers/docs/paper.pdf) · [Proof map](../../../answers/packages/warnow2023.2-quartet-maximizers/README.md)
