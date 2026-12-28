# Source audit

## Network space and sampling law

[Van Iersel, Janssen, Jones, Murakami and Reichling](https://arxiv.org/pdf/2608.12430#page=23) discuss mixing of topology chains in Section 4.2. Their question concerns finite leaf-labelled networks. Branch lengths, restricted network classes and particular likelihood models raise separate questions. The quantitative bound here uses the full simple space and strictly positive topology masses.

[Definition 7](https://arxiv.org/pdf/2608.12430) specifies the stem-rooted directed binary model. [Definitions 10 through 13](https://arxiv.org/pdf/2608.12430#page=12) determine the edit arcs. The ordered draws in [Section 3.1.1](https://arxiv.org/pdf/2608.12430#page=15) have denominators based on the full edge count. Equal edge draws remain in the experiment. The number of distinct adjacent topologies is generally smaller than the number of successful draws.

[Theorem 3](https://arxiv.org/pdf/2608.12430#page=16) uses the target ratio times the destination to source automorphism ratio. For different ranks the ratio of arc sample sizes also enters. At a birth from a network with `m` arcs this is `m²/(m+3)`. For unequal probabilities of choosing the two vertical types the reverse to forward type probability ratio enters as well. The accepted off-diagonal flow on topology classes is the minimum of the forward and reverse proposal flows. Its lower bound requires only that each direction admits an elementary draw. The [proposal checks](checks/source_check.py) count the complete fibers, verify exact ratios and compare the paired-marker multiplicity with a direct permutation count.

## Network paths

[Janssen, Heading in the right direction?](https://doi.org/10.7155/jgaa.00559) defines the top reticulation arrangement in Definition 13 and studies head-move connectivity. The radius proof in the manuscript uses both endpoints and reserves one leaf. In the blocked case a tail placement for the next rung precedes the current head placement. The short radius and the separate pendant construction are proved directly in the manuscript.

For pure move types the [published paper](https://pure.tudelft.nl/ws/portalfiles/portal/89352375/559.pdf) supplies simulation lengths. Theorem 2 and its lemmas apply to positive tiers for replacing a tail by heads. For replacing a head by tails, Propositions 3 and 4 cover the two relative-position cases, with the exception of two leaves and one reticulation. The summary wording of Theorem 3 differs from Proposition 4, so the argument uses the propositions directly. The [finite checks](checks/source_check.py) compute shortest simulation lengths on the enumerated tiers, including the immobile cases.

## Reference chains and enumeration

The product-coordinate comparison for the simple chains uses a direct variance proof. The separate multigraph sampler admits a comparison with the [Aldous chain](https://doi.org/10.1017/S096354830000417X) on unrooted cladograms. [Schweinsberg, Theorem 1](https://www.stat.berkeley.edu/users/aldous/Research/OP/schweinsberg.pdf) bounds its inverse spectral gap by a quadratic function of the leaf count. The distinguished leaf in this comparison is the stem tip. [Féray and Teyssier](https://arxiv.org/abs/2609.16955v2) address total variation mixing on that cladogram space.

[Levin and Peres, Theorem 13.16](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf) gives the comparison for the induced chain. The boundary is tested after taking a step. Harmonic extension with unnormalized restricted masses gives the same energy. The conditional stationary law follows by normalizing those masses.

[Yu and Zhang, Table 1](https://arxiv.org/pdf/2609.21772v2) supplies small simple-tier counts. The [enumerator](checks/verify.py) builds a larger multigraph tier and then selects the simple subset. The [slot checks](checks/hubs.py) expand pendant edges while keeping reticulation cores, enumerate the allowed hosts at each selected stage and verify the exact reverse edits. Numerical checks serve as tests of concrete implementations.
