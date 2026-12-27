# Reticulation-order rigidity in an optimal reticulation-visible orchard network

**Partial answer to `markin2019.1`.** An optimal reticulation-visible orchard network on five leaves displays three trees sharing a cluster, yet no sequence of reticulation orderings can separate it. Every incoming reticulation arc is essential. The minimum weighted RF cost is $\min(4w_e,2w_r)$, and the rigid network is optimal exactly for $w_r\le 2w_e$. For arbitrary inputs and fixed reticulation number, the excess over the unrestricted majority-vote minimum bounds the number of omitted consensus clusters across nearest displays.

On the given inputs a separated optimum exists for all nonnegative integer weights, and every nearest display of an optimum preserves consensus when $w_e>0$. For general inputs the latter conclusion holds at equality in the voting bound. Existence of separated optima and consensus in nearest displays without this condition remain open.

[Paper](docs/paper.pdf) · [Lean proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

## The example

The three input trees are

```text
Q1 = ((b,c),(d,(a,e)))
Q2 = ((b,c),(e,(a,d)))
Q3 = (c,(b,(e,(a,d))))
```

They share `C = {a,d,e}`. The explicit network displays all three, is reticulation-visible and orchard, and uses the minimum possible two reticulations. Nevertheless, it has no bridge whose downstream leaf set is `C`, and it has no eligible reticulation-ordering path with two or more vertices. Every source ordering sequence therefore leaves it unchanged, up to names of internal vertices.

For **all nonnegative integer weights**, the exact minimum over planted binary networks on these taxa is

\[
\min_M\left(w_e\sum_{i=1}^{3}\min_{T\text{ displayed by }M}\mathrm{RF}(Q_i,T)+w_r r(M)\right)
=\min(4w_e,2w_r).
\]

The two-reticulation witness attains `2*wr`. The middle input tree, treated as a network, attains `4*we`. The witness is optimal exactly when `wr ≤ 2*we`. The source assumes positive integer weights, a special case of this statement.

The separated competitor has a bridge from vertex 3 to vertex 5. The parent of reticulation 4 places b relative to c and the bridge. The parent of reticulation 8 places a within the cluster. An arbitrary rooted binary tree grafted at c preserves the RF distances, bypasses and rigidity.

## Consensus for arbitrary inputs

Group the inputs by chosen switching and decide separately for each cluster whether to include it. Strict majority minimizes total symmetric difference in each group. Minimizing over the assignments gives a lower bound even when no network realizes the majority families. A missing unanimous cluster costs one extra unit per affected input. At equality, all choices among tied nearest displays preserve consensus.

Lean checks the graph, displayed clades, essential arcs, orchard reductions, rigidity, exact cost, separated competitor, nearest displays, and voting bound. The grafting argument for larger leaf sets belongs to the paper.

## References

[Markin and Eulenstein](https://doi.org/10.4230/LIPIcs.WABI.2019.12) give the tree-child results. The orchard reductions use the conventions of [Cardona, Ribas and Pons](https://doi.org/10.1007/s11538-023-01239-z).
