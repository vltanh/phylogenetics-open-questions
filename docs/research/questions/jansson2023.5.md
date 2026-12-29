# Rooted triplet distance by clade intersections, leaf orders and internal branching

For rooted phylogenetic trees compute the product-weighted triplet profile by crossing clades, common leaf orders or a batch of internal-vertex pairs. A bounded number of internal paths and a bounded decreasing subsequence length of the chosen leaf permutation suffice for linear arithmetic time. Strict inversion counting reduces to unit-weight binary caterpillar distance.

Partial results on jansson2023.5, jansson2017.4 and the rooted part of sand2013.1. Lean proves crossing and sweep formulas, path and cut bounds, the inversion reduction, majority counting, elimination of cells without shared leaf children or branching, the slot bound, monotone rectangle prefixes and profile identities. Unrestricted linear time and the unrooted quartet problem remain open here.

[Paper](../../../answers/packages/jansson2023.5-crossing-triplets/docs/paper.pdf) · [Proof map](../../../answers/packages/jansson2023.5-crossing-triplets/docs/FORMALIZATION.md)
