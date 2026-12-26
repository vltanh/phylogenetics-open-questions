# Source audit

Carstens and Knowles, Discussion pp. 409–410, separately consider approximating
the species-tree likelihood search and using a prior on species topology
and branch lengths. Their Eq. (1), p. 401, sums over possible gene trees
within each locus. In their four-species application they estimate gene
trees from sequences and compare candidate species-tree likelihoods over
relative branch lengths. Their Fig. 4 is an accuracy assessment under
varying true tree depths and relative branch lengths, with no Bayesian
prior comparison. [Source paper](https://doi.org/10.1080/10635150701405560)
and [author PDF](https://best.phylolab.net/papers/2007Carstens_Knowles.pdf).

Liu and Pearl pp. 505–507, already cited by the source, develop a Bayesian
species-tree analysis from estimated gene-tree distributions. Heled and
Drummond, Eqs. (1) and (5), infer topology and divergence times jointly with
latent gene trees, using a reconstructed birth–death species time-tree prior.
Their error metrics include topology and branch score. These methods
integrate uncertainty about gene histories. [Liu and Pearl](https://doi.org/10.1080/10635150701429982)
and [Heled and Drummond](https://doi.org/10.1093/molbev/msp274).

Rannala and Yang, pp. 830–832, compare uniform labeled histories and uniform
rooted topologies on matched simulated sequence data with 16 species,
two or ten loci, and fixed priors on demographic parameters within each
simulation setting. Table 1 and Fig. 5 compare clade power and credible-set
coverage and size. Topology priors often affect precision at two loci, and
the prior favoring the correct shape gives smaller sets. Table 3,
pp. 833–834, separately compares prior means 0.0012, 0.012 and 0.12 for the
root age in the same empirical nuclear dataset, giving reported
probabilities 0.71, 0.71 and 0.70 for the first displayed grouping.
The population-size sensitivity is a separate perturbation, not a direct
root-age perturbation. The Table 3 footnote explicitly shows different
fully resolved posterior mode rankings in one low-θ case. Leaché and
Rannala's Fig. 4 and its discussion show inflated posterior support in
controlled BEST simulations with a misspecified θ prior.
[Rannala and Yang](https://doi.org/10.1093/sysbio/syw119)
and [Leaché and Rannala](https://doi.org/10.1093/sysbio/syq073).

Degnan and Salter Eq. (12) give the rooted three-species topology likelihood.
The new derivation uses that model with observed topology counts at
independent loci and identifies the internal branch in coalescent units.
The robustness theorem concerns the optimum topology for any shared
internal-length prior supported on a specified interval. It need not apply
to the full latent-gene-tree sequence likelihood of the source. The
all-state audit checked the exact ID and searched species-tree prior
comparisons in the catalogue. [Degnan and Salter](https://doi.org/10.1111/j.0014-3820.2005.tb00891.x).
