# A bounded-discordance extension of Bayesian species-tree inference

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source context](docs/SOURCES.md) · [Proof map](docs/FORMALIZATION.md) · [Verification](checks/VERIFICATION.md) · [Local checks](SUBMISSION.md)

**Claimed** for [liu2007.1](../../../questions/liu2007.1.json). A locus can follow the multispecies coalescent, a sampled replacement, a deep duplication with reciprocal loss or a shared unknown topology law. The model uses independent loci conditional on the parameters, one sample per species and finite gene-history likelihood tables. A flag indicates use of the affected component. Its probability depends on the chosen observation model and priors.

A positive polynomial solves the coalescent branch equation. Exponent propagation integrates beta priors on branch survival and the affected rate. A count calculation handles a Dirichlet affected law with a binomial truncation certificate. The [continuous example](checks/continuous.py) computes posterior tree weights and locus flags on a quartet using transfer and loss kernels.

With unrestricted affected laws and minimum internal length t in coalescent units, the uniform species-topology threshold is (1 − exp(−t))/(2 − exp(−t)). A local cherry exchange realizes equality on the full gene-tree space. The robust test can use noisy observations with calibrated scores. The threshold does not identify causal histories, and a noninformative channel can erase the entire signal.

The [source archive](palomar-source.zip) contains the manuscript, formal proofs and checks. The public proof targets are AI reviewed and Lean verified with Lean, verified Con-Ron and NanoDa.
