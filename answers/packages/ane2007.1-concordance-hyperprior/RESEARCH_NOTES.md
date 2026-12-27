# Research checkpoint and novelty ledger

## Original question

`ane2007.1`: learn the concentration of Bayesian concordance analysis using a noncommittal hyperprior (Ané et al., 2007, Discussion p. 421). No main-branch question package or earlier matching PR was found in the parent audit at task start.

## Established in this draft

A complete finite-topology hyperprior integrability criterion; a positive-normalizer criterion; equivalence of hyperprior and posterior propriety under common likelihood support; exact finite-base table expansion; and conditional factorizations for the proper uniform-normalized-concordance prior.

## Literature exclusions

- Escobar and West (1995) already introduced influential concentration-hyperprior auxiliary methods. We do not claim inventing concentration learning or Gamma/Beta augmentation.
- George and Zhang (2000), *Posterior Propriety in Some Hierarchical Exponential Family Models*, studies tail conditions and improper priors for multinomial–Dirichlet models. We do not claim the first observation that flat concentration priors fail.
- Ané et al. (2007) itself gives the finite-topology Dirichlet prior and prior pairwise concordance. We do not claim those formulas.
- A general title-level search did not identify the exact latent likelihood-support exponent classification, but this is a limited search. A literature reviewer must judge novelty relative to prior Dirichlet concentration propriety results.

## Why the result remains partial

The original term “noncommittal” does not specify an invariance, reference-prior, or decision-theoretic objective. The paper gives one interpretable proper prior and a usable update; it does not settle a universal prior choice, posterior concentration, calibrated species-tree decisions or chain mixing.

## Further directions, not proved claims

1. Formalize the support-cover interpretation as a cardinality equivalence and study its computational complexity for arbitrary likelihood masks. The paper instead defines the exponent by first appearances, matching the existing Lean statement exactly.
2. Carry out an end-to-end integration with a current concordance sampler and measure effective sample size per second. Prior-only independence proposals are a baseline; the supplied auxiliary update avoids replacing finite-base table counts by occupied topology counts.
3. Prove quantitative perturbation bounds when MCMC zeros are replaced by small positive masses. The qualitative discontinuity of the endpoint exponent is established by explicit examples; no uniform convergence rate is claimed.
4. Compare proper priors on normalized concordance, expected occupied topology count and concentration. A preferred hyperprior needs an explicit statistical criterion.

## Source URLs

- https://doi.org/10.1093/molbev/msl170
- https://academic.oup.com/mbe/article/24/2/412/1146040
- https://ane-www.cs.wisc.edu/bucky/prior.html
- https://doi.org/10.1080/01621459.1995.10476550
- https://citeseerx.ist.psu.edu/document?doi=13597a8701a6162b88a2f538fe940722acbfff04&repid=rep1&type=pdf
