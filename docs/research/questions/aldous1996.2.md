# Group elimination for random cladograms

[Conjecture 2 of Aldous](https://www.stat.berkeley.edu/~aldous/Papers/me69.pdf#page=9) asks whether the Yule, uniform and comb laws exhaust the exchangeable families satisfying group elimination. Fix a proper nonempty set of labels before drawing the tree. Given that this set is a clade, the tree on the remaining labels must have its usual distribution. The [published results](../../../answers/packages/aldous1996.2-published-elimination-and-bicombs/README.md) give the classical examples.

## A counterexample with full support

Give a labelled tree on $n\ge2$ leaves with root child sizes $a,b$ probability $8ab/(2^n n!)$. Summing over possible grafts of the prescribed clade leaves the same weighting on the surviving tree. This law gives the particular balanced quartet $((1,2),(3,4))$ probability $1/12$. The comb, uniform and Yule laws give it $0$, $1/15$ and $1/9$, respectively. A uniform order with a marker gives another counterexample supported on bicombs.

[Hexagon preprint](https://hexagonmath.org/abs/2612.12089v2) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2612.12089v2) · [Paper](../../../answers/packages/aldous1996.2-two-comb-counterexample/docs/paper.pdf) · [Source and checks](../../../answers/packages/aldous1996.2-two-comb-counterexample/README.md) · [Lean proofs on labelled trees](../../../answers/packages/aldous1996.2-two-comb-counterexample/CLAIM_MAP.md)

## What pair deletion determines

Assume exchangeability and sampling consistency. Under [Markov branching](../../../answers/packages/aldous1996.2-group-elimination/README.md), conditioning a prescribed pair to be a cherry preserves the remaining tree law at every size exactly for the classical models. If the children given their label sets are independent draws from a common sampling-consistent family, the possible laws are the classical models and the counterexamples above. In either setting, for $N\ge8$ the pair tests through $N$ determine the law through $N$ up to the choice of a listed family. The cutoff is sharp.

In the unrestricted setting a full-support perturbation of the Yule law passes every pair test through eight leaves but fails a four-leaf deletion test at that size. Pair elimination at every size forces at least logarithmic growth of the mean cherry count outside the comb and marked-order families. It remains open whether pair elimination at every size implies group elimination and whether the known examples exhaust the solutions.

[Splitting rule proofs](../../../answers/packages/aldous1996.2-group-elimination/CLAIM_MAP.md)

## Standalone Lean projects

The [labelled tree project](https://github.com/vltanh/phylogenetics-open-questions/blob/ca7d1134e06ad56c98b346aaeba61c29e0af7c12/lean/palomar/Bicomb/comparator.json) formalizes the counterexamples and the extensions for finite tree distributions. The [splitting rule project](https://github.com/vltanh/phylogenetics-open-questions/blob/4b887820bfa5a63045cf4b6b286caa78d51a245e/lean/palomar/GroupElimination/comparator.json) covers the recursion and the algebra of Section 6. Each link points to the comparator at the checked commit. The Lake project path is `lean` and the formalization metadata is beside the comparator.
