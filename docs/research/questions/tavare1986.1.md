# Estimate calibrated node ages under a common nucleotide process

`tavare1986.1` · Section V (Estimating divergence time from a calibrated tree), p. 82. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/tavare1986/paper.pdf#page=13) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/tavare1986/questions.toml#L4)

Extend the estimation of divergence times from a calibrated tree to other Markovian substitution models, in particular the general reversible models, and adapt Kaplan and Risko's method for several species of known phylogeny to this problem.

A draft on GitHub uses ratios of normalized log-determinant distances to estimate internal ages consistently on a known clock tree with a fixed positive age calibration and a common stationary irreducible finite-time nucleotide process. It gives the joint delta-method covariance. Ratios of the original Kaplan–Risko approximations retain their small-divergence restriction.

## Results and evidence

- **Calibrating time by stationary pair distances** (resolution). Under a fixed positive age calibration and a common stationary irreducible finite-time nucleotide process, normalized log-determinant distances consistently estimate internal ages by ratios on a known tree. The construction handles all general reversible generators and the common-exit Kaplan–Risko generator, and gives a joint delta-method covariance. A direct ratio of the original Kaplan–Risko approximations retains their small-divergence approximation. [Answer](../../../answers/answer--tavare1986.1-calibrated-pair-distances.json) · [Scope record](../../../relationships/tavare1986.1--answer--tavare1986.1-calibrated-pair-distances.json)

Proofs and source comparisons are in [tavare1986-calibrated-markov/README.md](../../../answers/packages/tavare1986-calibrated-markov/README.md).

## Executable checks

- [answers/packages/tavare1986-calibrated-markov/verify.py](../../../answers/packages/tavare1986-calibrated-markov/verify.py) returned success. Recovered ages 80 and 40. Covariance agrees with 64 single-column perturbations.

Source-page evidence for this comparison: lexical page lead only. Physical PDF page(s): 13.
