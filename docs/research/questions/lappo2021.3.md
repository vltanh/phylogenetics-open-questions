# Count the histories passing through a prescribed configuration

`lappo2021.3` · Section 10.3 (Extensions), first paragraph, p. 80. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/lappo2021/paper.pdf#page=16) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/lappo2021/questions.toml#L18)

How many labeled histories of $S$ are such that the realization of gene tree $S$ on species tree $S$ can display a given root ancestral configuration $c$, that is, how many minimal-to-maximal paths in the digraph $D(S)$ pass through a chosen vertex?

A draft on GitHub associates the chosen root configuration with the descendant-closed set of completed events. Multiplying the forest hook-length counts on that set and its complement gives exactly the number of labelled histories whose path visits the configuration.

## Results and evidence

- **A forest hook formula for histories through a specified ancestral configuration** (resolution). A closed formula counts exactly the labelled histories whose path visits the specified vertex. [Answer](../../../answers/answer--lappo2021.3-history-through-frontier.json) · [Scope record](../../../relationships/lappo2021.3--answer--lappo2021.3-history-through-frontier.json)

Proofs and source comparisons are in [lappo2021.1-frontier-counts/README.md](../../../answers/packages/lappo2021.1-frontier-counts/README.md).

## Executable checks

- [answers/packages/lappo2021.1-frontier-counts/check.py](../../../answers/packages/lappo2021.1-frontier-counts/check.py) returned success. Passed 1690 labelled gene-tree/root-split cases and counting reductions for m≤5.

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 16.
