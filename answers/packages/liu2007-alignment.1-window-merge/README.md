# Selective reopening of group alignments for Divide-ant-msa

This package addresses [liu2007-alignment.1](../../../questions/liu2007-alignment.1.json), the proposal on p. 625 to align groups of input rows with Divide-ant-msa and merge them progressively. The result uses the source's exact sum-of-pairs score from p. 623.

A two-letter family loses a quadratic number of score points when both optimal group alignments are kept fixed. A merge that reopens one table column recovers the unrestricted optimum. The exact product dynamic program generalizes this repair to selected windows of two input profiles. Within each open window, identical fragments stay synchronized in every optimum and need only one prefix coordinate.

- [Manuscript](docs/paper.pdf), [TeX source](docs/paper.tex), [source audit](docs/SOURCES.md), and [credits](docs/CREDITS.md)
- [Python implementation](checks/solver.py) and [independent checks](checks/verify.py)
- [Draft Lean model](lean/WindowMerge/Model.lean), [proof targets](lean/palomar/WindowMerge/Solution.lean), and [Palomar map](lean/palomar/WindowMerge/formalization.yaml)
- [Standalone source archive](submission/liu2007-alignment.1-window-merge-palomar.zip) and [checksum](submission/SHA256SUMS)

Run `python checks/verify.py` and `python checks/package.py --check` with the Python standard library. The `merge` function takes two nonempty tuples of equal-width rows, with `None` for gaps, and two lists of sorted disjoint half-open column windows. Remove each group's all-gap columns before indexing. The return value contains the merged rows, the optimal score, and both group state counts. With the right profile locked, `rank_single_windows` compares candidate left windows using shared frozen prefix and suffix tables. [Submission scope](SUBMISSION.md)
