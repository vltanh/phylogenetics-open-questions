# Anomalous gene trees and the size of a wicked forest

For a fixed rooted species topology, a gene tree is anomalous if some positive internal lengths make it more likely than the matching topology. In a wicked forest each member has one length assignment at which **every other member beats it simultaneously**.

[Research draft](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Reproduction instructions](VERIFICATION.md)

## Results

A finite integer test decides which gene topologies can be anomalous on a prescribed species topology. It also decides simultaneous comparisons. For each source, form the probability differences in the edge survival variables, clear positive denominators and test all signs at the same point of an explicitly bounded grid. The proof supplies a stopping rule even for negative instances. Summing capped counts of qualifying topology sublists gives an exact finite formula for the maximum on any given taxon set. The grid bound is too large for practical enumeration.

The rooted maxima are **M(6) = 3, M(7) = 7 and M(8) = 15**. For eight taxa with every leaf in a cherry in every tree, the maximum is **12**, and the maximizing topology set is unique up to relabelling. The unrestricted eight-taxon upper bound uses exhaustive computer-assisted search. Evaluations for larger taxon sets and the linear correction in the logarithmic asymptotic remain open in this analysis.

For rooted and unrooted observations the sharp growth is **log M(n) = ½ n log n + O(n)**. For rooted trees with exactly k cherries and k/n tending to α, the leading constant is α. The proof aligns trees using one marked taxon per cherry and constructs factorial families on combs of cherries.

On the ordered comb family, empirical frequencies of rooted gene-tree cherries recover the species tree. At regularly spaced cherry-coalescence probabilities the minimax locus complexity is of order **k² log(k/δ)** for error probability **0 < δ ≤ 1/4**, under the backbone-length assumptions in the paper.

## Verification scope

The [Lean library](lean/WickedForests.lean) proves the grid criterion, the topology tests and the finite sum for the population-history probability law. It verifies the exact integer certificates for six, seven and fully paired eight taxa, the positive-length witnesses and the weighted inequalities for unrestricted eight taxa. The [proof map](docs/FORMALIZATION.md) identifies the formal estimates used for the asymptotic and inference arguments.

The unrestricted eight-taxon search coverage is checked by separate compiled Lean and C++ programs. The paper justifies the sampling interpretation, the search reductions, shape counting, couplings and statistical arguments. The [verification guide](VERIFICATION.md) explains the distinction between these checks and the kernel proofs.

## Estimator

```sh
python3 recover.py < rooted-gene-trees.json
```

The input is a JSON array of independent rooted gene trees on the same set of at least five taxa. A leaf is a string. A node is a pair of children, as in `[[["a","b"],"s"],["c","d"]]`. The output is a rooted tree in the same representation, or `null` if the required pairs or their frequency order cannot be resolved. In the even comb, the two deepest slots form one unordered fork and may tie.
