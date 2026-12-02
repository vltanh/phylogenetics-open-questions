# Count configurations under arbitrary coalescence precedences

`lappo2021.4` · Section 10.3 (Extensions), second paragraph, p. 80. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/lappo2021/paper.pdf#page=16) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/lappo2021/questions.toml#L25)

Given partial information on the temporal order of the coalescences of S on S (for example that coalescence ℓi precedes ℓj), count the root ancestral configurations c displayed by some realization satisfying these ordering conditions, that is, the vertices met by a given subset of minimal-to-maximal paths.

A draft on GitHub identifies the attainable root configurations with the ideals of the event poset after the reported precedences are imposed. A cycle gives zero configurations. An ideal-counting recurrence gives an exact algorithm, and a reduction from counting antichains proves #P-completeness under polynomial-time counting reductions, already for matching binary trees.

## Results and evidence

- **Counting root ancestral configurations subject to temporal precedences** (resolution). All strict precedence reports are handled, including inconsistent lists. Exact counting is #P-complete under polynomial-time counting reductions. [Answer](../../../answers/answer--lappo2021.4-precedence-counting.json) · [Scope record](../../../relationships/lappo2021.4--answer--lappo2021.4-precedence-counting.json)

Proofs and source comparisons are in [lappo2021.1-frontier-counts/README.md](../../../answers/packages/lappo2021.1-frontier-counts/README.md).

## Executable checks

- [answers/packages/lappo2021.1-frontier-counts/check.py](../../../answers/packages/lappo2021.1-frontier-counts/check.py) returned success. Passed 1690 labelled gene-tree/root-split cases and counting reductions for m≤5.

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 16.
