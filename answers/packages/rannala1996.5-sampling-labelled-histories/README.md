# Monte Carlo likelihoods and sampling of labelled histories

Rannala and Yang propose estimating substitution parameters by conventional maximum likelihood (ML), approximating integrals and sampling the histories that carry most of the posterior mass. Their Eq. (11) conditions on a history. The sum over histories and integration over ancestral times are separate computational costs. [Original discussion, p. 309](https://doi.org/10.1007/BF02338839)

In their follow-up, Yang and Rannala take conventional ML estimates of the substitution rate and transition/transversion parameter on the ML tree. For each ranked labelled history they average conditional sequence likelihoods over simulated node times (and, in the hierarchical analysis, over birth and death rates). With a fixed number of independent replicates, Eq. (13) is an unbiased, consistent Monte Carlo estimate of the history's integrated likelihood. They then use proposals between labelled histories, instead of enumerating every history, in a nine-primate analysis. The output approximates posterior history probabilities. Their use of finitely accurate, cached likelihood estimates entails numerical approximation in the chain as well. [Yang and Rannala, pp. 719–722, Eqs. (9)–(19)](https://www.rannala.org/reprints/1997/Yang1997.pdf#page=3)

The 1996 formulation offers importance sampling as one possibility. Equation (13) samples the prior directly. The follow-up paper treats improved importance proposals as a separate research direction on p. 723, catalogued under yang1997-bayesian.2.

## Repository history and credit

The catalogue relationships, package map, earlier ID-to-PR ledger, and titles, branches and descriptions of open and closed PRs through #729 yielded no earlier answer to these specific requests. The inherited answer to rannala1996.3 concerns sensitivity to a Yule prior.

Ziheng Yang and Bruce Rannala published the estimation and Monte Carlo procedures. OpenAI Codex compared the sources and prepared this catalogue record for the Formal Phylogenetics project. The proposed relationships await independent assessment.
