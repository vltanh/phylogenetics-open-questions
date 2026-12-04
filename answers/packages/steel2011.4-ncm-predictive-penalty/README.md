# Predictive log loss with no common mechanism

Answer to `steel2011.4` for the usual independent-replicate target. A replication draws one new pattern on the same tree at each site, with the site's true fixed edge vector and independent root states and transitions. [Steel, 2011, p. 104](https://doi.org/10.1093/sysbio/syq069)

In the full symmetric NCM model with one observation per site, a constant training pattern uniquely fixes all site edge lengths to zero. The expected negative log likelihood on independent replicates is infinite for strictly positive finite generating lengths, while AIC is finite. A positive compact lower length bound gives finite risk, but at any fixed positive true vector the risk diverges at least logarithmically as the fitting bound goes to zero while the AIC contribution stays bounded.

Even in a positive compact model with only one varying edge per site, averaging over two parameter sequences drawn from different priors can give identical joint training laws and different expected replicate risks. No training-only statistic uniformly estimates that risk from one observation per site. A second independent pattern per site gives an unbiased paired correction. In the two-taxon binary case, the usual unit correction per parameter is recovered uniformly on compact interior intervals when the number of training and test replicates per site both grow.

Holder, Lewis and Swofford give the numerical AIC ranking result for CM versus NCM in Theorem 1 and flag its asymptotic assumptions. Susko, Lanfear and Roger separate conditional and marginal targets for partitions and mixtures. A marginal prediction rule for a previously unseen site uses a different estimand. [Holder et al., 2010](https://doi.org/10.1093/sysbio/syq028), [Susko et al., 2026](https://doi.org/10.1093/sysbio/syag013)

## Reproduce

```sh
python -B checks/verify.py
```

The standard-library verifier computes synthetic binary and JC quartet laws by exact hidden-state summation with rational transition probabilities. Log-loss checks use floating point on those exact laws.

- [Manuscript TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Likelihood and paired-score routines](code/ncm.py)
- [Pinned draft Lean project](lean/) and [Palomar metadata](lean/palomar/NCMAIC/)
- [Standalone source archive](submission.zip) and [checksum](SHA256SUMS)

The Lean draft gives the finite tree likelihood and actual same-site loss, using extended nonnegative reals for infinite risk. It states ten targets. The algebraic paired-score identity has a draft proof, and nine Solution proofs are unfinished. The randomized-estimator extension and variance arguments remain in the manuscript. Lean compilation and Comparator execution are deferred.

Research directed by The-Anh Vu-Le. Mathematical analysis, drafting, code, and draft formalization by OpenAI Codex. The manuscript credits the original question and earlier mathematical work.
