# Confidence-weighted triplets and mandatory exclusions

Van Iersel et al. ask whether level-two reconstruction can optimize over confidence weights and exclude specified rooted triplets. [Section 5, item 7, p. 679](https://doi.org/10.1109/TCBB.2009.22)

Byrka et al. give a level-two coverage guarantee for nonnegative rational confidence weights. He et al. study exact feasibility for taxon-disjoint forbidden triplets at unrestricted level and signed unit-weight coverage for galled networks. [Published comparison](../../../answers/literature--vaniersel2009.13--weighted-coverage-and-forbidden-triplets.json)

The exact reconstruction draft uses a root-blob generator recurrence on reduced binary networks, with hard requirements and exclusions enforced by an integer penalty after clearing rational denominators. It returns an optimal graph or detects infeasibility. At level two the bound is $O(11^n+m)$ score and address operations for $n$ taxa and $m$ observations. Bit complexity depends on the encoded weights. [Manuscript, Theorem 3 and Corollary 4](../../../answers/packages/vaniersel2009-uniqueness.4-optimal-weighted-networks/docs/paper.pdf)

Lean verifies the rectangular partition, rational scaling, penalty reduction and feasibility test given an exact integer optimum. The manuscript and executable checks establish the generator recurrence and construction. [Verification](../../../answers/packages/vaniersel2009-uniqueness.4-optimal-weighted-networks/docs/REPORT.md)
