# The probability of minimum Sackin imbalance

Catalogue Q284 asks how counts of Sackin-extremal trees affect evolutionary distributions on tree space. On rooted binary trees with a fixed number of taxa, the minimum has different probabilities under uniform labelled PDA sampling and Yule–Harding branching. For eight taxa these probabilities are 1/429 and 1/63. Adding a ninth taxon raises them to 4/715 and 1/24. [Paper](paper.pdf) · [LaTeX](paper.tex) · [Fischer’s original question, final discussion](https://doi.org/10.1007/s00026-021-00539-2)

Write $n=2^k+t$, with $0\le t\le2^k$. The PDA probability is `choose(2^k,t) / Catalan(n−1)`. Fischer's Theorem 7 proves the numerator as a count of ordered trees. The Yule probability is the coefficient at budget $t$ computed by summing products of the two daughter-clade probabilities over all budget allocations and dividing by $n-1$. All minimizing shapes have the same sum of leaf depths. They can carry distinct individual Yule probabilities.

## Statement audit

The sole numbered theorem of the paper is Theorem 1. It is exactly `SackinProbabilities.minimum_probabilities` in the [Lean source](SackinProbabilities.lean). The formal sample spaces count internal nodes, one fewer than the leaf count.

| Lean declaration | Hypotheses and scope | Conclusion |
| --- | --- | --- |
| `minimum_iff`, `minimumEvent_eq` | Every integer $k\ge1$, $0\le t\le2^k$, every plane tree on $2^k+t$ leaves | Minimization against **every** binary tree of the same size is equivalent to all leaves lying at depths $k,k+1$. Filtering the full size class gives exactly the layer constructed by budget splits. |
| `layer_card` | Every nonnegative $k,t$, including excessive budgets | The layer contains `choose(2^k,t)` plane trees. |
| `labelled_layer` | Every nonnegative $k,t$, $n=2^k+t$ | The sum of the numbers of canonical least-label-first assignments on trees in the layer equals its plane count times $n!/2^{n-1}$. |
| `yule_normalized`, `yule_layer` | Every nonnegative internal-node count, or every nonnegative $k,t$, respectively | Ordered Yule root-split probabilities sum to one on each entire size class. Their sum on a layer equals the stated budget convolution. |
| `pda_minimum`, `yule_minimum`, `minimum_probabilities` | Every integer $k\ge1$ and $0\le t\le2^k$ | The actual uniform unordered labelled topology probability and the normalized Yule probability of the global minimum event equal the two expressions in Theorem 1. |

The paper additionally derives probabilities of the maximum (caterpillar), identifies concentrated and evenly distributed expansion patterns as the individual plane Yule extremizers within the minimum event, and gives the two models’ exponential rates at all limiting fractions of expanded slots. The finite-block Yule rate bracket has width at most $2^{-h}\log 3$ at height $h$. These supplementary deductions have manuscript proofs. The Lean theorem covers the finite minimum probabilities.

## Reproduction

The package uses Lean 4.19.0 and the sibling [depth index](../q283-sackin-depth-indices) and [PDA](../q287-pda-colless) packages. From this directory run

```sh
lake exe cache get
lake build
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The [checker](verify.py) independently splits uniformly chosen leaves to obtain the exact Yule law through ten taxa and enumerates canonical unordered labelled trees through eight taxa. It finds extrema by computing every score. Separately it tests concentrated and evenly distributed minima and the sum of their individual probabilities over all 65,536 placements on sixteen available slots.
