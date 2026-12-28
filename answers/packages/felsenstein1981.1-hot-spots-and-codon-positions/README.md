# Likelihood iteration with latent hot spots and known codon positions

Felsenstein already gives the two-point mixture at one site on p. 374. The work left there is to alter branch-length iteration and allow three position-dependent rates. An observed codon-position class and an unobserved hot-spot assignment enter the calculation differently. [Felsenstein, p. 374, “Extensions”](https://doi.org/10.1007/BF01734359)

Let Lᵢ(r) be the pruning likelihood at site i with all branch lengths multiplied by r. In Felsenstein and Churchill, Eq. (17) sets the transition matrix of rate categories. Setting their persistence parameter λ to zero makes each row equal to the class-weight vector. With two classes, weights x and 1−x, the probability for independent sites is the product of xLᵢ(r₁)+(1−x)Lᵢ(r₂). Their branch iteration uses pruning vectors from the two sides of the branch and first and second derivatives of this likelihood. A shortened step is tried when a Newton step fails to increase the likelihood. This gives an optimization method on a specified tree, without assuming a unique global maximizer. [Felsenstein and Churchill, Eq. (17), pp. 98–100 and Appendices A–B](https://doi.org/10.1093/oxfordjournals.molbev.a025575)

A known first, second or third codon position instead selects its own multiplier cᵢ. The same code computes Lᵢ(cᵢrⱼ) within regional rate category j. A single regional category recovers the purely position-specific model. The hemoglobin analysis reports a fit with three codon-position multipliers and two regional rates. This also explains why a nucleotide-position model answers the original question without modelling entire codons as states. [Felsenstein and Churchill, pp. 99–101, “Regional and Site-Specific Rates” and data example](https://doi.org/10.1093/oxfordjournals.molbev.a025575)

## Repository history and credit

Earlier PRs address the separate clock-optimization and protein questions from the same page. The package map, all-state PR search through #729 and earlier stable-ID ledger gave no earlier answer to the two rate-across-sites requests together. [PR 726](https://github.com/vltanh/phylogenetics-open-questions/pull/726) · [PR 727](https://github.com/vltanh/phylogenetics-open-questions/pull/727)

Joseph Felsenstein proposed the mixture. Joseph Felsenstein and Gary Churchill published the branch iteration and site-specific analysis. OpenAI Codex compared the sources and prepared this catalogue record for the Formal Phylogenetics project. The proposed relationships await independent assessment.
