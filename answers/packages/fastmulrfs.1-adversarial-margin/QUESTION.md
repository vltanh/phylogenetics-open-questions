# Rare adverse families and consistency

Molloy and Warnow pose [Conjecture 7](https://doi.org/10.1093/bioinformatics/btaa444) in Section 3 on page i61. The catalogue identifier is `fastmulrfs.1`. The generic model permits duplication and loss probabilities that depend on the gene and edge, with each probability strictly below one.

The [paper](docs/paper.pdf) distinguishes the following conditions.

* An absolute threshold would guarantee consistency for all IID models on a fixed topology with adverse probability below a positive ε. Theorems 14 and 15 rule this out. The model parameters can depend on ε and stay fixed while the sample size grows.
* A signal-relative condition compares the probability of a complete true witness to the probability of any incompatible split. Theorem 5 gives a geometric bound when the former is greater.
* With different parameters for each gene, even zero adverse probability can leave a common uninformative input with probability bounded away from zero. Theorem 7 concerns estimators using compressed data.

The conclusions concern exact constrained optimization with the complete-family split rule and true gene genealogies. A small-rate neighborhood at fixed edge lengths is a different condition. Theorem 9 supplies such a sufficient region.
