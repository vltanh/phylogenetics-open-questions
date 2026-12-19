# Minimum Genotype Removal with a common site in repeated pairs

[Question](../../../questions/gramm2003-consensus.34.json) · [Gramm, Section 10.1.2, p. 173](https://d-nb.info/973911271/34) · [Source formulation](../../../questions/gramm2003-consensus.34.json)

The [pivot draft](../../../answers/packages/gramm2003-consensus.34-intersecting-supports/docs/paper.pdf) gives a constructive $O(4^k\operatorname{poly}(n,m))$ algorithm when the pairs of sites occurring in multiple distinct heterozygous supports have a common site. If there is no repeated pair, a failing restriction needs at most four rows. The pivot class includes arbitrarily long odd cycles. It combines the local tests with signed vertex deletion and a separate fixed-phase search. [Formal scope and tests](../../../answers/packages/gramm2003-consensus.34-intersecting-supports/README.md) · [Relationship](../../../relationships/gramm2003-consensus.34--answer--gramm2003-consensus.34-intersecting-supports.json)

The [component draft](../../../answers/packages/gramm2003-consensus.34-phase-obstructions/README.md) gives a different parameterization by the largest component of distinct supports joined by shared site pairs. Both results allow an immutable ancestral haplotype or a free ancestor. Tractability in the deletion budget alone on arbitrary inputs remains open.
