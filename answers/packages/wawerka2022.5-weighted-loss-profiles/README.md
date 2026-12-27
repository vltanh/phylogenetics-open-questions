# Conflict resolution for duplication and loss in tree-child networks

Conflict resolution computes the exact Pareto frontier of duplication and loss scores over displayed trees of a rooted binary tree-child network. A relaxed score table stores minimum loss at each duplication count. A disagreement between parental choices determines a branch. The search takes at most $2^{r+1}-1$ calls for $r$ reticulations and returns an optimum for any nonnegative linear combination of the costs.

Gene labels may repeat or omit species. Loss starts at the image of the gene root. Each frontier vector can use its own switching. The dynamic program on the network takes $O(2^r |N|m^2)$ arithmetic operations for $m$ gene leaves. The contribution is the conflict-resolution method for combined costs.

## Applying the search

A disagreement can occur when one path uses a reticulation and another expects that incoming edge to be deleted. Fix the parent at that reticulation throughout the network and recompute the profiles in each branch. If all selected frontier witnesses are consistent, extend their choices independently.

```sh
python3 -B checks/run.py checks/example.json
```

The [example](checks/example.json) specifies a network, a rooted binary gene tree and weight queries. Each output point lists a displayed species tree attaining the score. Zero weights can give further tied scores outside the frontier.

Read the [paper](docs/paper.pdf), the [implementation notes](docs/implementation-notes.pdf), the [Lean proof map](docs/FORMALIZATION.md) and the [verification instructions](VERIFICATION.md).

## Prior work

[Wawerka et al.](https://doi.org/10.1186/s13015-022-00218-8) develop conflict resolution for deep coalescence and duplication and ask about combined costs in their conclusions. [To and Scornavacca](https://doi.org/10.1186/1471-2164-16-S10-S6) optimize the combined score by biconnected components. [Libeskind-Hadas et al.](https://doi.org/10.1093/bioinformatics/btu289) use Pareto profiles for reconciliation.
