# Identify a published calibrated clock analysis for four or more species

`tavare1986.2` · Section V (Estimating divergence time from a calibrated tree), p. 82. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/tavare1986/paper.pdf#page=2) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/tavare1986/questions.toml#L11)

Extend the stochastic methods for divergence-time estimation to four or more species with known phylogeny.

Yang and Yoder give calibrated clock-likelihood estimates of divergence times on a specified tree. Their application to 35 mammals includes multiple calibrations and global-clock estimates in Table 4, providing the extension beyond the original three species.

## Results and evidence

- **Calibrated dating on a known multispecies tree** (resolution). Calibrated clock likelihood estimates divergences on a specified tree with four or more species. Yang and Yoder give the models and an application to 35 mammals including multiple calibrations and global-clock estimates in Table 4. [Answer](../../../answers/answer--tavare1986.2-multispecies-clock-dating.json) · [Scope record](../../../relationships/tavare1986.2--answer--tavare1986.2-multispecies-clock-dating.json)

Proofs and source comparisons are in [tavare1986-calibrated-markov/README.md](../../../answers/packages/tavare1986-calibrated-markov/README.md).

## Executable checks

- [answers/packages/tavare1986-calibrated-markov/verify.py](../../../answers/packages/tavare1986-calibrated-markov/verify.py) returned success. Recovered ages 80 and 40. Covariance agrees with 64 single-column perturbations.

Source-page evidence for this comparison: lexical page lead only. Physical PDF page(s): 2.
