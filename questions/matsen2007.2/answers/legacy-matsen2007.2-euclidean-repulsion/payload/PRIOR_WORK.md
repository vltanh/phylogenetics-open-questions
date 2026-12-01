# Prior-work audit and scope decision

**Question:** `matsen2007.2`, Mixture models and nonidentifiability, theoretical.

The catalogue asks for the parameter zone in which a branch-length mixture
on one tree lies closer, in a meaningful sense, to the expected site
frequencies of another topology than to those of the original topology.
Source: Matsen and Steel (2007), final section before Acknowledgements,
p. 771, [DOI](https://doi.org/10.1080/10635150701627304).

Audit completed November 29, 2026. This is a bounded search, not a guarantee
that every related unpublished or inaccessible result has been found.

## Repository search

The catalogue and repository tree were searched for the exact ID and for
mixture, repulsion, nonidentifiability, closest-tree, Fourier, CFN, and
Euclidean-distance terminology. The coordinator also searched reachable
repository history with `git log --all -G 'matsen2007[.]2' -- '*.md' '*.tex'`
and the corresponding broader topic searches. No previous approach to
this question was found. The audited main base was
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

GitHub all-state pull-request searches for the exact IDs `matsen2007.2`
and `matsen2007.3` returned no matching PRs. Broader Matsen/mixture/topic
searches were inspected. Existing work on `matsen2007.1` (PR #272),
`matsen2008.2` (PR #39), and `matsen2008.4` (PR #174) was excluded from
selection. No catalogue status or existing question directory was edited
for this result.

## Primary literature inspected

| Source | What it already answers | Relationship to this draft |
| --- | --- | --- |
| Matsen and Steel, *Phylogenetic mixtures on a single tree can mimic a tree of another topology*, Systematic Biology 56 (2007), 767–775. [DOI](https://doi.org/10.1080/10635150701627304), [author PDF](https://matsen.fredhutch.org/papers/matsen2007phylogenetic.pdf). | Exact cross-topology mimicry and conditions on a parameterized set; source of the broader parameter-zone question. | Exact mimicry and existence are credited as established. Our example has positive distance to every unmixed tree, and our result classifies a nearest-tree region in a specified metric. |
| Štefankovič and Vigoda, *Phylogeny of mixture models: robustness of maximum likelihood and non-identifiable distributions*, Journal of Computational Biology 14 (2007), 156–189. [DOI](https://doi.org/10.1089/cmb.2006.0126), [author PDF](https://www.cs.rochester.edu/~stefanko/Publications-new/J12.pdf). | Theorem 2 supplies a likelihood-inconsistency construction; Section 6.2 supplies nonidentifiability examples. The alternating pendant form occurs up to relabelling. | Neither the family, the phenomenon, nor a likelihood theorem is claimed new. The elementary pairwise four-point switch threshold also agrees with ours; the full 16-pattern Euclidean optimum requires the additional global argument. |
| Steel, Hendy, Székely and Erdős, *Spectral analysis and a closest tree method for genetic sequences*, Applied Mathematics Letters 5 (1992), 63–67. [DOI](https://doi.org/10.1016/0893-9659(92)90016-3). | A closest-tree method based on spectral transformation. | A generic projection in log-Fourier edge coordinates was rejected as a candidate contribution. |
| Álvarez González, *Adaptation of closest tree method for a two state quartet to Jukes–Cantor tripod trees*, Revista de Matemática: Teoría y Aplicaciones 30 (2023). [DOI](https://doi.org/10.15517/rmta.v30i1.50357), [primary PDF](https://www.scielo.sa.cr/pdf/rmta/v30n1/1409-2433-rmta-30-01-71.pdf). | Section 2.2, equation 7 explicitly applies `r_j=−½ log ρ_j`, then a Moore–Penrose inverse to the spectrum. | This is a logarithmic spectrum metric. Its formula does not supply an ordinary probability-space Euclidean projection theorem. |
| Álvarez González, Balám-Narváez, Angulo and Duchen, *Advances and applications of the closest-tree algorithm and Hadamard conjugation in phylogenetic inference*, preprint (2024). [DOI](https://doi.org/10.1101/2024.12.06.627223). | Develops closest-tree/Hadamard methods and explicit quartet calculations. | Relevant prior projection methods; no matching global raw-probability L2 phase classification for this mixture was located. |
| Casanellas, Fernández-Sánchez and Garrote-López, *Distance to the stochastic part of phylogenetic varieties*, Journal of Symbolic Computation 104 (2021), 653–682. [DOI](https://doi.org/10.1016/j.jsc.2020.09.003), [preprint](https://arxiv.org/abs/1912.02138). | Studies distances to stochastic phylogenetic varieties for JC and K3P. | Nearest stochastic phylogenetic models are established research. The models and parameter characterization differ; no matching CFN theorem was found. |

Web searches combined `mixed branch repulsion`, `CFN`, `mixture`,
`closest tree`, `Euclidean distance`, `least squares`, `quartet`,
`Hadamard conjugation`, and `Fourier projection`. Primary papers were used
to distinguish logarithmic-spectrum projection from ordinary Euclidean
distance between actual site-pattern probabilities.

## Selection and novelty boundary

The oldest available question with a tractable meaningful subfamily was
selected: `matsen2007.2` (2007). A generic log-spectrum quadratic projection
was parked after the prior-art search. An unrestricted maximum-likelihood
claim was not attempted in this directory. The result instead uses the
ordinary probability metric and proves a global symmetry reduction for
all competitors, an explicit cubic fit, an exact phase boundary on a
uniform contrast interval, a data-dependent extension, and a certified
robustness radius for both competing topologies.

**Literature already answers part of the question:** misleading mixtures,
exact mimicry, the alternating source construction, and related
likelihood inconsistency were established in 2007. The broader parameter
zone is not settled by those facts. Our proposed additional result is
limited to the stated equal-mixture family and its certified neighborhoods.

**Status remains Partial.** Arbitrary mixture weights and pendant patterns,
the high-contrast region when the certificate fails, four-state models,
and likelihood/KL objectives remain open in this work. No source author
has reviewed or endorsed this draft.
