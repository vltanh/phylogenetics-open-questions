# Can a census reveal the root at the critical eigenvalue?

[Mossel and Peres](https://doi.org/10.1214/aoap/1060202828) ask whether observing the counts of the states in a generation can distinguish a fixed pair of ancestral states at $b|\lambda_2|^2=1$. [Mossel's survey](https://www.stat.berkeley.edu/~mossel/publications/inf_survey.pdf#page=6) states the ergodic case as Conjecture 2.

Every finite irreducible channel loses this information. At the threshold, the maximum distance between census laws at depth $n$ has order $n^{-1/2}$. The proof converts counts to continuous observations in disjoint lattice cells. This preserves all tests of exact counts and allows comparison with Gaussian transitions over blocks of generations.

When the channel is reducible, survival of descendants outside a closed class can reveal the root. The paper gives a necessary and sufficient condition covering all finite channels and all starting states.

[Hexagon preprint](https://hexagonmath.org/abs/2701.00532v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2701.00532v1) · [Paper](../../../answers/packages/mossel2003.1-critical-census/docs/paper.pdf) · [Source and checks](../../../answers/packages/mossel2003.1-critical-census/README.md) · [Source audit](../../../answers/packages/mossel2003.1-critical-census/SOURCE_AUDIT.md) · [Lean statements](../../../answers/packages/mossel2003.1-critical-census/CLAIM_MAP.md)

The [standalone package](https://github.com/vltanh/phylogenetics-open-questions/tree/203422ad4b810a2eec98ad6b48a171a8fda1b607) has project path `lean`. The [comparator](https://github.com/vltanh/phylogenetics-open-questions/blob/203422ad4b810a2eec98ad6b48a171a8fda1b607/lean/palomar/CriticalCensus/comparator.json) sits beside its Challenge, Solution and formalization metadata.
