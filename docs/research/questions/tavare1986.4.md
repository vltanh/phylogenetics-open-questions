# Delimit the evidence for branch-specific asymmetric substitution models

`tavare1986.4` · Section VI (Conclusions), p. 83. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/tavare1986/paper.pdf#page=15) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/tavare1986/questions.toml#L25)

Fit more general substitution models that allow for the asymmetry observed in third-codon-position data, and use them to assess the stability of divergence-time estimates based on sequence data.

Tavaré fitted different processes to bovine and mouse third-position data. Later simulations quantify date bias under nonstationary and nonreversible generators. The calibrated asymmetric refit to the motivating serum-albumin and alpha-fetoprotein data remains unresolved.

## Results and evidence

- **Asymmetric substitution fits to third codon positions** (partial answer). Tavaré fitted models with different branch processes to bovine and mouse third-position data and compared substitution lengths. Simulation work also measures date bias under nonstationary and nonreversible generators. A calibrated asymmetric refit to the motivating serum-albumin and α-fetoprotein data is unresolved in this audit. [Answer](../../../answers/answer--tavare1986.4-asymmetric-codon-fits.json) · [Scope record](../../../relationships/tavare1986.4--answer--tavare1986.4-asymmetric-codon-fits.json)

Proofs and source comparisons are in [tavare1986-calibrated-markov/README.md](../../../answers/packages/tavare1986-calibrated-markov/README.md).

## Executable checks

- [answers/packages/tavare1986-calibrated-markov/verify.py](../../../answers/packages/tavare1986-calibrated-markov/verify.py) returned success. Recovered ages 80 and 40. Covariance agrees with 64 single-column perturbations.

Source-page evidence for this comparison: lexical page lead only. Physical PDF page(s): 15.
