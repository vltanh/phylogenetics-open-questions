# Determine root and total counts for nonmatching trees

`disanto2020.2` · Section 6 (Discussion), p. 4448. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/disanto2020/paper.pdf#page=23) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/disanto2020/questions.toml#L11)

Analyze root and total ancestral configurations for nonmatching gene trees and species trees, where a nonmatching gene tree can have more configurations than the matching one.

Lappo and Rosenberg characterize the root lattice and the extremum with the gene tree fixed. A draft on GitHub computes root and total configuration counts for every nonmatching pair and characterizes the maximizing gene trees when the species tree is fixed. Limit laws and asymptotic moments under distributions on nonmatching pairs remain open.

## Results and evidence

- **Counting ancestral configurations and root-lattice paths for every nonmatching pair** (partial answer). Exact root and total counts for every nonmatching pair and fixed-species root maximizers. A random-pair limit law or asymptotic moment theory analogous to the original paper remains open. [Answer](../../../answers/answer--lappo2021.1-frontier-counts.json) · [Scope record](../../../relationships/disanto2020.2--answer--lappo2021.1-frontier-counts.json)
- **Literature evidence for disanto2016.2** (partial answer). Lappo and Rosenberg, Proposition 10, Theorem 11 and Corollary 12 classify root configurations and species-tree maximizers when the gene tree is fixed. See answers/packages/lappo2021.1-frontier-counts/README.md. [Answer](../../../answers/literature--disanto2016.2.json) · [Scope record](../../../relationships/disanto2020.2--literature--disanto2016.2.json)

Proofs and source comparisons are in [lappo2021.1-frontier-counts/README.md](../../../answers/packages/lappo2021.1-frontier-counts/README.md).

## Executable checks

- [answers/packages/lappo2021.1-frontier-counts/check.py](../../../answers/packages/lappo2021.1-frontier-counts/check.py) returned success. Passed 1690 labelled gene-tree/root-split cases and counting reductions for m≤5.

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 23.
