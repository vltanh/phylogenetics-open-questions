Current verification: all 23 original targets, whole audit and actual con-ron/NanoDa/Lean passed; scope remains Partial. See [docs/AUDIT.md](docs/AUDIT.md). The following is the original research/source-review provenance.

# Research ledger

## Selection and source audit

`snapp.2` is an untouched 2012 question in the exact catalogue family `species-tree / Full likelihood and Bayesian inference`. The source asks why deleting branch mutation had little effect on reconstructed topology, and requests theory and applications. The target is substantially older than current computational-improvement questions and has a concrete structural route.

Primary sources examined:

- Bryant et al. 2012, DOI [10.1093/molbev/mss086](https://doi.org/10.1093/molbev/mss086), including p. 1927 and the model discussion. [Author-hosted PDF](https://rosenberglab.stanford.edu/papers/BryantEtAl2012-MolBiolEvol.pdf).
- Nielsen et al. 1998, DOI [10.1111/j.1558-5646.1998.tb03692.x](https://doi.org/10.1111/j.1558-5646.1998.tb03692.x): original mutation-free population model.
- RoyChoudhury, Felsenstein and Thompson 2008, DOI [10.1534/genetics.107.085753](https://doi.org/10.1534/genetics.107.085753): mutation-free pruning algorithm.
- RoyChoudhury 2013, [arXiv:1304.3691](https://arxiv.org/abs/1304.3691): within-model identifiability, not a mutation/no-mutation equivalence result.
- DeGiorgio and Degnan 2010, DOI [10.1093/molbev/msp250](https://doi.org/10.1093/molbev/msp250): existing symmetric-binary triple consistency. This package does not relabel that result as new.

Focused searches covered SNAPP mutation misspecification, mutation-free identifiability, no-branch-mutation triples, and observational equivalence. No exact three-allele equivalence / conditional quartet `5/8` threshold result was found. This is a limited literature audit, not proof of novelty.

## Established

The paper's main contribution is the **exact conditional quartet-star representability classification**, its **sharp root-variance threshold**, and an **explicit rational separating example**. The common low-order reparameterization explains a mechanism behind the observation in the original paper.

## Routes deliberately not claimed

- The ordinary covariance/tree hierarchy is classical background; the new draft does not claim to invent it.
- The low-order equivalence does not imply equality of all-taxon likelihoods.
- A four-allele misspecification witness does not show a wrong best-fitting topology.
- A star witness is not promoted to a strictly resolved binary-tree theorem by an unquantified continuity argument.
- Conditioning on global polymorphism before taking triple marginals differs from conditioning the triple itself.
- The beta-root condition is essential to the quartet obstruction; an arbitrary mixing law can absorb terminal attenuation.

## Remaining work

1. Quantify perturbations to positive internal branches, allowing all competing no-mutation trees and their boundary fits.
2. Determine the pseudo-true topology for full mutation-free likelihoods on resolved species trees.
3. Extend the conditional characterization to unequal root allele frequencies and more general ascertainment.
4. Complete kernel verification of the source-reviewed Lean draft.
