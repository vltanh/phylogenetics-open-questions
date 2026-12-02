# Calculate neighbor-joining reconstruction probabilities from cones

`eickmeyer2008-geometry.1` · Section 6 (Open Problems), Question 1, p. 94. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/eickmeyer2008-geometry/paper.pdf#page=14) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/eickmeyer2008-geometry/questions.toml#L4)

Can the NJ cones be used to analyze how the NJ algorithm behaves when each pairwise distance is modelled as $D_0 + \varepsilon$, with $D_0$ the unknown true tree metric and $\varepsilon$ independent normally distributed errors?

Xi, Xie, Yoshida and Forcey integrate Gaussian distance errors over neighbor-joining cones and work out a five-taxon example conditional on a specified true distance vector. The same finite union of history cells gives the probability with independent Gaussian errors of unequal positive variances.

## Results and evidence

- **Gaussian probabilities of neighbor-joining output cones** (resolution). This answers the feasibility of using the NJ cones for independent Gaussian errors, conditional on the true distance vector. The paper gives a five-taxon numerical example. The package gives the finite history-cell formula for heteroscedastic positive variances. [Answer](../../../answers/answer--eickmeyer2008-geometry.1-gaussian-cones.json) · [Scope record](../../../relationships/eickmeyer2008-geometry.1--answer--eickmeyer2008-geometry.1-gaussian-cones.json)

Proofs and source comparisons are in [eickmeyer2008-geometry.1-gaussian-cones/README.md](../../../answers/packages/eickmeyer2008-geometry.1-gaussian-cones/README.md).

Source-page evidence for this comparison: approximate character match 99.24%; page needs confirmation. Physical PDF page(s): 14.
