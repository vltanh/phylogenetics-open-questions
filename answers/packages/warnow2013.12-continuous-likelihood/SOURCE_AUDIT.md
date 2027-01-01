# Warnow's question and related results

## Target and conventions

[Tandy Warnow, 2013](https://doi.org/10.1007/978-1-4471-5298-9_6), Definition 2 on p. 99 and section 6.5.2.2 on p. 127, asks whether maximum likelihood is absolute fast converging. Success means reconstruction of the unrooted topology under Jukes–Cantor evolution. The polynomial may depend on confidence and on fixed positive bounds on the generating lengths. The procedure works without being given the bounds. The definition does not state the degrees of internal vertices. [Warnow's treatment of likelihood](https://doi.org/10.1371/currents.RRN1308) uses rooted binary trees and topology suprema. The main theorem covers that convention, allowing suppression of the root. Theorem C gives the obstruction for a genuinely unresolved tree.

## Likelihood and continuous lengths

[Roch and Sly](https://doi.org/10.1007/s00440-017-0793-x), Definition 2.2, Theorem 1 and section 2.3, use a known bounded grid for truth and fitting, including inverse polynomial spacing for the polynomial guarantee. They also give logarithmic bounds in a short-branch regime. [Zhang, Rao and Warnow](https://doi.org/10.4230/LIPIcs.WABI.2018.8) and [Le et al.](https://doi.org/10.1109/TCBB.2020.2990867) describe likelihood as absolute fast converging. The issue here is the supremum over unrestricted continuous lengths. No logarithmic guarantee is deduced for that search.

[Dinh et al.](https://doi.org/10.1214/17-AOS1592), Assumption 2.2, section 2.4 and Theorems 6.2 and 6.3, study regularized likelihood with known upper length and lower pendant bounds. Their separation and concentration ingredients apply on the restricted domain. Their discussion identifies the upper bound on fitted lengths as a limitation. [Gronau, Moran and Snir](https://doi.org/10.1002/rsa.20372) address reliable inference in the presence of short edges by a different procedure.

## Ingredients

[Erdős et al.](https://users.renyi.hu/~elp/Short/ErdosSSW-RSA99.pdf) use nearby representatives and quartet determination. [Moan and Rusinko](https://arxiv.org/abs/1405.2464) treat linked systems of quartets. The proof in the article connects the two sides of one specified split separately. Its cross determinant comparison works without dividing by a fitted determinant, including at singular fits. The true path calculation uses the paralinear identity of [Lake](https://doi.org/10.1073/pnas.91.4.1455) and [Lockhart et al.](https://doi.org/10.1093/oxfordjournals.molbev.a040136).

[Tang et al.](https://arxiv.org/abs/2310.10107v4), Appendix C, give normalized upward rounding, multiplicative control after summing over hidden variables and a square root likelihood estimate. These arguments concern probability bounds. The fitting criterion in the article optimizes the continuous score throughout.

[Ota et al.](https://doi.org/10.1093/oxfordjournals.molbev.a026358) analyze boundary likelihood tests. [Zhang, Dinh and Matsen](https://doi.org/10.1080/01621459.2020.1778481) study edge collapse with adaptive penalties on a given topology. [Jermiin et al.](https://doi.org/10.1093/oxfordjournals.molbev.a025739) and [Whidden et al.](https://doi.org/10.1093/sysbio/syz047) discuss consensus or sets of high-likelihood topologies. Theorems B and C concern strict intersection of the splits across the entire likelihood window.
