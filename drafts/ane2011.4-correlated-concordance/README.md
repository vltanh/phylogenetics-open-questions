# Exact scoring for spatially correlated Bayesian concordance

## Status: Claimed

The original **`ane2011.4` (2011)** request is to build spatial correlation
into BCA by modifying its Dirichlet-based tree prior. The hierarchical
copy/refresh model supplies this prior, preserves the one-location
marginals, and adds explicit distance-dependent covariance. Exact collapsed
scoring makes it usable with uncertain gene-tree assignments. This claims
completion of that theoretical construction, not a new recombination model,
empirical benchmarking, or external verification. The Lean drafts remain
source reviewed and uncompiled.

For a proposed assignment of trees to `m` ordered loci, the package computes
the exact integrated prior in **O(m²) arithmetic operations** under a
copy-or-refresh Dirichlet model. Only visited-tree prior masses and the total
concentration are needed, even if the complete tree space is enormous.

For any clade, it also returns an exact finite **Beta mixture for its population
concordance factor**, including its mean and variance, and the posterior total
number of refreshes. Unvisited mass, unequal spacings, zero or unit persistence,
and impossible assignments are handled explicitly.

The copy/refresh linkage kernel is credited to Falush, Stephens and Pritchard
(2003). The claimed advance is the exact polynomial collapse and BCA scoring
application; neither that prior model nor Dirichlet conjugacy is claimed as new.
The algorithm scores one assignment, making it usable for collapsed BCA MCMC
ratios. It does not sum over every uncertain assignment in polynomial time, prove
rapid mixing, or prove a resulting species-tree estimator consistent.

For a clade with mean frequency `μ`, total Dirichlet concentration `A`,
and endpoint persistence `R` (the product over intervening spacings), the
unconditional indicator covariance is exactly

\[
\mu(1-\mu)\frac{1+AR}{A+1}.
\]

This is the original shared-Dirichlet covariance plus a spatial term. The
model construction itself therefore answers the requested autocorrelation
question; sampler performance and species-tree consistency are additional
applications, not missing parts of that prior definition.

## Files

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact rational calculator](score.py), [input example](examples/input.json),
  and [independent enumeration](checks/verify.py).
- [Lean library](lean/CorrelatedConcordance), [independent Challenge](lean/palomar/CorrelatedConcordance/Challenge.lean),
  [Solution](lean/palomar/CorrelatedConcordance/Solution.lean), and
  [submission instructions](SUBMISSION.md).
- [Mathematical/formal boundary](docs/SCOPE.md).

## Run

```sh
python score.py examples/input.json
python checks/verify.py
python checks/verify_spatial.py
python lean/scripts/sync_targets.py --check
```

The example's exact assignment prior is **671/259200**, its clade-frequency
posterior mean is **237/427**, and the posterior refresh-count probabilities
for 3, 4, and 5 draws are **540/671, 126/671, and 5/671**. The population
concordance factor differs from the fixed sample fraction of assigned trees.

Inputs use strings for rational numbers. `alpha` supplies the positive prior
mass of every visited tree; `concentration` includes all unvisited trees.
For a clade calculation, `clade` lists the visited tree labels in that clade
and `clade_mass` is its total prior mass, including unvisited trees. No
unvisited tree needs enumeration. `persistence[i]` is the probability of copying
the previous tree without drawing afresh. A refresh can repeat the same tree.

## Verification status

- **725 exact scenarios pass**, including literal chronological mask enumeration,
  posterior means and second moments, sequence-probability normalization,
  persistence boundaries, unvisited masses and the semigroup law.
- The Lean draft proves full chronological-mask compression from a factor-grouping
  permutation certificate, explicit nonnegative normalized mixture coefficients,
  posterior moment formulas, BCA recovery, and dense-array length/operation bounds.
- **Nine additional exact spatial covariance/stationarity scenarios pass** by
  exhaustive chronological-mask marginalization.
- **24 independent Palomar target headers and shared definitions match.**
- No library/Solution admissions or custom axioms are intended. The Challenge's
  target holes are deliberate.
- **Lean compilation and kernel verification have not run**, as requested.
  Comparator, NanoDa, the runtime axiom audit, and Palomar submission have not run.

The continuous Dirichlet/Beta density identities are cited background. The formal
scope is the new finite algebra, with exact coefficient operations and a full
chronological history bridge. The Python grouping compiler, memory implementation,
and any actual MCMC program are outside Lean. These boundaries are repeated in the
paper and submission metadata.

## Sources

- Ané et al. (2007), [Bayesian Estimation of Concordance among Gene Trees](https://doi.org/10.1093/molbev/msl170).
- Ané (2011), [Detecting Phylogenetic Breakpoints and Discordance from Genome-Wide Alignments for Species Tree Reconstruction](https://doi.org/10.1093/gbe/evr013), pp. 255–256.
- Falush, Stephens and Pritchard (2003), [Inference of Population Structure Using Multilocus Genotype Data: Linked Loci and Correlated Allele Frequencies](https://doi.org/10.1093/genetics/164.4.1567).

The package follows `fischer2025-perfect.3-fixing-taxon-extremum`. It is a research
draft awaiting kernel checks and specialist novelty review, not a Palomar
submission or acceptance.

## Reproducible archive

The complete handoff is in [submission.zip](submission.zip), with a
[payload manifest](SUBMISSION_FILES.sha256) and [archive checksum](submission.zip.sha256).
Run `python3 checks/package_submission.py --check` to verify it. The
[coordinating review](docs/COORDINATOR_REVIEW.md) records checks and limits.
