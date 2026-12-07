# Lean scope

[Alignments](lean/ColumnReliability/Alignments.lean) uses the distinct-row hypothesis to place each selected residue at its block's ordered column key. Prefix and suffix positions preserve strict row order. Ranking used keys fits the resulting alignment within the total number of residues. Finite pushforwards prove the equivalence of partition and alignment marginal feasibility.

[Laws](lean/ColumnReliability/Laws.lean) proves attainment and interpolation of payoff endpoints, the expected pair count, and the identity expressing a partition separation as half the sum of its block cuts. [Symmetry](lean/ColumnReliability/Symmetry.lean) proves that uniform relabeling realizes a compatible common-marginal law supported on each attainable pair count. [Thresholds](lean/ColumnReliability/Thresholds.lean) proves the sharp threshold interval given the adjacent attainable counts, including realization of every probability between the endpoints.

The manuscript provides the sparse endpoint witnesses, the cut linear program for the lower all-correct endpoint, the dynamic program for neighboring attainable counts, and the closed-form specialization to the all-correct event. It also gives the computational complexity and incoherence examples.

The [Challenge](lean/palomar/ColumnReliability/Challenge.lean), [Solution](lean/palomar/ColumnReliability/Solution.lean), [Comparator configuration](lean/palomar/ColumnReliability/comparator.json) and [axiom audit](lean/scripts/Audit.lean) specify the exported proofs.
