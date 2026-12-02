# Enumerate configurations for every nonmatching pair

`disanto2016.2` · Section 6 (Conclusions), p. 846. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/disanto2016/paper.pdf#page=16) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/disanto2016/questions.toml#L11)

Enumerate ancestral configurations for nonmatching gene trees and species trees, where a nonmatching gene tree can have more root and total configurations than the matching one.

Lappo and Rosenberg identify the nonmatching root lattice as a principal ideal and characterize the maximizing species trees for a fixed gene tree. A draft on GitHub counts configurations at each internal species node by factoring over maximal pure gene clades. It gives the total for every input pair and characterizes all gene trees maximizing the root count for a fixed species tree.

## Results and evidence

- **Counting ancestral configurations and root-lattice paths for every nonmatching pair** (resolution). Gives an exact set description and polynomial-arithmetic count for arbitrary nonmatching input pairs at every internal node and in total, with all fixed-species maximum root-count gene trees. [Answer](../../../answers/answer--lappo2021.1-frontier-counts.json) · [Scope record](../../../relationships/disanto2016.2--answer--lappo2021.1-frontier-counts.json)

Proofs and source comparisons are in [lappo2021.1-frontier-counts/README.md](../../../answers/packages/lappo2021.1-frontier-counts/README.md).

## Executable checks

- [answers/packages/lappo2021.1-frontier-counts/check.py](../../../answers/packages/lappo2021.1-frontier-counts/check.py) returned success. Passed 1690 labelled gene-tree/root-split cases and counting reductions for m≤5.

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 16.
