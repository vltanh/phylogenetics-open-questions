# Source audit

Liu and Pearl, Abstract and Discussion pp. 512–513, ask to extend the
Bayesian gene-tree hierarchy beyond lineage sorting. They explicitly mention
model-adequacy diagnostics and protecting species-tree estimates when
discordant processes are rare. The question concerns the joint uncertainty
in gene histories and species trees. The model uses a finite conditional
gene-likelihood table and carries that uncertainty in its likelihood.
[Original paper](https://doi.org/10.1080/10635150701429982)

Wen and Nakhleh, Fig. 1 and Eq. (1), pp. 440–442, fit a full hierarchical
model of independent locus alignments, coalescent gene trees and a reticulate
species history. Rasmussen and Kellis's DLCoal has an explicit
duplication/loss process and a coalescent conditional on the locus tree.
Their Bayesian reconciliation uses a supplied species tree. Li et al.'s
MLMSC adds cross-species transfer, ILS and linkage to a gene-family process.
Its simulation and inference implications establish a model foundation for
multiple sources of discordance. These process models have different
parameters and targets from the arbitrary affected topology law here.
[Wen and Nakhleh](https://doi.org/10.1093/sysbio/syx085) ·
[Rasmussen and Kellis](https://doi.org/10.1101/gr.123901.111) ·
[Li et al.](https://doi.org/10.1093/sysbio/syaa084)

Gruenstaeudl et al., Fig. 1 and pp. 194–196, compare posterior gene trees
and posterior-predictive gene trees using discrepancies to check fit of the
MSC. Steel et al., Theorem 7 and General Discussion, prove rooted-triplet
consistency in stated regimes of their random transfer model and discuss
mixtures of genes undergoing sorting or transfer. Their clean and
transfer components have constrained biological laws. The unrestricted model permits
arbitrary affected topology probabilities and gives the corresponding
worst-case boundary.
[P2C2M](https://doi.org/10.1111/1755-0998.12435) ·
[Steel et al.](https://pubmed.ncbi.nlm.nih.gov/23340439/)

Chen, Gao and Ren give robust testing in Huber contamination neighborhoods
and the TV modulus for indistinguishability. The overlap proof in the paper
is the finite-law form of that established criterion. Degnan and Salter's
Eq. (12), pp. 31–33, specializes to the rooted triple topology probabilities
with one lineage per species. The hierarchical calculation couples these ingredients to an
exact finite hierarchical Bayesian calculation and a sharp class-specific
threshold. [Chen, Gao and Ren](https://doi.org/10.1214/16-EJS1216) ·
[Degnan and Salter](https://doi.org/10.1111/j.0014-3820.2005.tb00891.x)

[Degnan et al.](https://doi.org/10.1093/sysbio/syp008) analyze rooted triple consensus under the clean coalescent. [Allman et al.](https://doi.org/10.1007/s11538-024-01339-4) use edge survival probabilities for polynomial quartet concordance factors. The branch calculation here uses nonnegative Bernstein coefficients for finite-state jumps with strictly decreasing integer exit rates. It permits continuous priors on branch exposures in coalescent units. The result concerns independent loci and a finite observation model. Chronological event reconstruction and scalability to large alignments lie outside that claim.
