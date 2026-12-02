# Count root configurations and maximal paths for nonmatching trees

`lappo2021.1` · Section 10.1 (Summary of results), first paragraph, p. 79. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/lappo2021/paper.pdf#page=15) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/lappo2021/questions.toml#L4)

Use the recursive decomposition for nonmatching tree pairs (Theorem 11) to extend the counts of root ancestral configurations and of minimal-to-maximal paths obtained for matching tree families to nonmatching gene tree and species tree pairs.

A draft on GitHub factors the root configurations of every labelled rooted binary gene-tree and species-tree pair over maximal pure gene clades. A forest hook-length formula counts the minimal-to-maximal paths. For an explicit nonmatching caterpillar family the two counts are $m^2$ and $\binom{2m-2}{m-1}$.

## Results and evidence

- **Counting ancestral configurations and root-lattice paths for every nonmatching pair** (resolution). Counts both root configurations and all minimal-to-maximal paths for every pair, and supplies explicit closed expressions on a nonmatching family. [Answer](../../../answers/answer--lappo2021.1-frontier-counts.json) · [Scope record](../../../relationships/lappo2021.1--answer--lappo2021.1-frontier-counts.json)

Proofs and source comparisons are in [lappo2021.1-frontier-counts/README.md](../../../answers/packages/lappo2021.1-frontier-counts/README.md).

## Executable checks

- [answers/packages/lappo2021.1-frontier-counts/check.py](../../../answers/packages/lappo2021.1-frontier-counts/check.py) returned success. Passed 1690 labelled gene-tree/root-split cases and counting reductions for m≤5.

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 15.
