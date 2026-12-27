# Source and scope

R. Cai and C. Ané, *Assessing the fit of the multi-species network coalescent to multi-locus data*, Bioinformatics 37(5), 634–641 (2021), DOI [10.1093/bioinformatics/btaa863](https://doi.org/10.1093/bioinformatics/btaa863).

The [NSF-hosted article and supplement](https://par.nsf.gov/servlets/purl/10225145) describe the outlier test. Section 4.2 derives an asymptotic variance expression and then conjectures star minimization. Section 3.2 estimates a source-centred second moment in finite simulations. The supplement's quartet indexing, uniform margins and two/three-overlap joint matrices were checked directly. The finite result therefore keeps the actual marginal rejection probability and its bias term. It does not substitute a new statistic or silently interpret the finite example as closure of the asymptotic conjecture.

## Background


- J. F. C. Kingman, *The coalescent*, Stochastic Processes and their Applications 13 (1982), 235–248, [doi:10.1016/0304-4149(82)90011-4](https://doi.org/10.1016/0304-4149(82)90011-4): exchangeability and restriction consistency.
- Finite continuous-time Markov backward equations and their uniqueness identify the rational coefficient certificate with the two-deme probability. The certificate equations are new finite calculations here. The general method is standard.
- C. A. J. Klaassen and J. A. Wellner, *Efficient estimation in the bivariate normal copula model: normal margins are least favourable*, Bernoulli 3(1) (1997), 55–77, [doi:10.2307/3318652](https://doi.org/10.2307/3318652): Hermite covariance expansion. The [author manuscript](https://sites.stat.washington.edu/jaw/JAW-papers/jaw-klaassen-97Berntxt.pdf), Section 6, equations 6.84, 6.88 and 6.93, gives the expansion used in the analytic discussion. Published numbering may differ.
- [NIST DLMF §18.18](https://dlmf.nist.gov/18.18), equations 18.18.27–28: Hille–Hardy and Mehler formulas underlying the numerical Laguerre interpretation.

The corrected finite laws, witness calculations and finite whole-data gap are the claimed contribution. Gaussian expansions, central limit theory, Markov backward equations and count convolution are not presented as new general techniques.

## Independent checks and review

The star laws were calculated using two different state spaces: direct ranked-merger histories and rooted labelled topologies weighted by compatible rankings. The two-deme polynomial was derived independently using labelled forests and canonical unlabelled shapes. The finite moment gap was obtained both from pair tables and from every weighted triple of the 105 complete gene topologies.
