# The joint prior for a sampled species history and its node times

Rannala and Yang (1996) point out that incomplete species sampling affects the branching prior. Their criterion for a usable replacement is a joint distribution for the phylogeny and divergence times. The source makes no universal claim that a particular sampling law fits every clade. [Original discussion, p. 308](https://doi.org/10.1007/BF02338839)

Yang and Rannala (1997) specify constant per-lineage birth and death rates and sampling at the present with common inclusion probability ρ. Their tree is the reconstructed tree of the sampled extant species. They condition on sample size s and the time of the root. The other s−2 branching times have the order-statistic density in Eq. (3). Each of the s!(s−1)!/2^(s−1) ranked labelled histories has equal probability. Equations (5)–(6) multiply this discrete probability by the time density, with Eq. (7) giving the equal-birth-and-death-rate limit. An unranked topology receives the sum over its compatible rankings. Taking ρ=1 recovers the 1996 density, and setting the death rate to zero as well gives complete-sampling Yule. [Yang and Rannala, pp. 717–719, Eqs. (1)–(7)](https://www.rannala.org/reprints/1997/Yang1997.pdf#page=2)

This supplies the requested prior under random present-day sampling. Preferential selection of representatives by a taxonomist would require a different law for inclusion.

## Repository history and credit

The catalogue relationships, package map, earlier ID-to-PR ledger, and titles, branches and descriptions of open and closed PRs through #729 yielded no earlier answer to these specific requests. The inherited answer to rannala1996.3 concerns sensitivity to a Yule prior.

Ziheng Yang and Bruce Rannala derived the sampled-tree prior using the reconstructed birth–death process. OpenAI Codex compared the sources and prepared this catalogue record for the Formal Phylogenetics project. The proposed relationships await independent assessment.
