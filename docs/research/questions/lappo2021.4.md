# Root configurations under coalescence precedences

Lappo and Rosenberg ask for the number of root ancestral configurations attained by at least one realization of a matching tree subject to reported temporal constraints. [Section 10.3, p. 80](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/lappo2021/paper.pdf#page=16)

Add the reported comparisons to the descendant-before-ancestor relation. A cycle gives zero configurations. For acyclic reports, the configurations are the order ideals after omitting the terminal root merger. Deleting the up-set or down-set of one event gives an exact recurrence. The general count is #P-complete under polynomial-time counting reductions. [Answer and proof](../../../answers/packages/lappo2021.4-precedence-counting/README.md)

Lean verifies the ideal recurrence and the empty-order count. The event-to-lineage correspondence and the realization used for the hardness reduction are given in the proof. [Lean declarations](../../../formalizations/lean--lappo2021.4-precedence-counting--lean.json)
