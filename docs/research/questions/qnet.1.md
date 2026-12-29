# Quartet weights from heterogeneous loci for circular split networks

For heterogeneous Jukes–Cantor loci the mean internal length of each quartet resolution can be estimated without a supplied order or gene trees. Under a common circular order and a fixed distance cap, $M$ independent loci with logarithmically many sites each suffice for simultaneous error $O(M^{-1/2})$ at fixed confidence and taxon count. The bound transfers to every proposed internal split. Both rates are sharp over arbitrary finite mixtures, even on a single quartet topology. Pooled likelihood weighting can discard a true minority split. At a fixed order on at least five taxa, independent zero-fixing calibrations preserve every exact profile precisely when they use a common nonnegative scale on supported rows.

The target is mean internal path length, with zero contribution from a locus that lacks the resolution. Loci are independent draws from the same finite mixture, with independent sites conditional on the tree and its lengths. The distance cap is known. The guarantee concerns the weights supplied to QNet. It gives no guarantee for its greedy ordering under noise.

[Paper](../../../answers/packages/qnet.1-calibration-rigidity/docs/paper.pdf) · [Proof map](../../../answers/packages/qnet.1-calibration-rigidity/docs/FORMALIZATION.md)
