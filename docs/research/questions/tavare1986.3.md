# Compute transition and transversion probabilities from a fitted rate matrix

`tavare1986.3` · Section VI (Conclusions), p. 82. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/tavare1986/paper.pdf#page=15) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/tavare1986/questions.toml#L18)

Use estimation in the Markov substitution models of the paper as another statistical approach to estimating transition and transversion probabilities.

Under a stationary reversible nucleotide model, expected transition and transversion event rates give substitution-event probabilities after normalization. The finite-time joint table gives probabilities for observed endpoint differences, which can include multiple substitutions. A draft on GitHub derives both quantities and their denominators.

## Results and evidence

- **Estimating the two substitution-class probabilities** (resolution). From the stationary reversible nucleotide model, expected transition and transversion counts per site give substitution-event probabilities after normalization. The fitted finite-time joint table also gives endpoint transition and transversion differences, which can include multiple substitutions. [Answer](../../../answers/answer--tavare1986.3-transition-transversion-flux.json) · [Scope record](../../../relationships/tavare1986.3--answer--tavare1986.3-transition-transversion-flux.json)

Proofs and source comparisons are in [tavare1986-calibrated-markov/README.md](../../../answers/packages/tavare1986-calibrated-markov/README.md).

## Executable checks

- [answers/packages/tavare1986-calibrated-markov/verify.py](../../../answers/packages/tavare1986-calibrated-markov/verify.py) returned success. Recovered ages 80 and 40. Covariance agrees with 64 single-column perturbations.

Source-page evidence for this comparison: lexical page lead only. Physical PDF page(s): 15.
