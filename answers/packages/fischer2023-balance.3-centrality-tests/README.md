# Phylogenetic balance and centrality aggregates

The maximum, minimum, mean, median and variance of vertex closeness or Perron centrality fail both the balance and imbalance definitions on rooted binary tree shapes. The Perron conclusion covers Euclidean normalization and the alternative minimum-entry-one convention. The unit-weight examples also refute a claim that the axioms hold for all positive branch weightings. [Manuscript](docs/paper.pdf) · [Source conventions](docs/CREDITS.md)

```sh
python -B checks/certificate.py
python -B checks/independent.py
python -B checks/package.py --check
```

The first certificate encloses each positive eigenvector using subtree ratios and rational eigenvalue bounds. The independent check brackets the largest eigenvalue by positive definiteness and encloses the vertex values with shifted linear systems. Both check distance aggregates and comparison signs without floating-point calculations.

Lean verifies the all-vertex closeness witnesses, both exact ties, the real-valued balance and imbalance failures, and failure of a universal positive weighting assertion. It also proves the minimum-entry-one obstruction and the generic positive-vector eigenvalue enclosure. The other Perron aggregate comparisons are manuscript results with rational executable certificates. [Scope](docs/REPORT.md) · [Comparator](lean/palomar/Centrality/comparator.json)
