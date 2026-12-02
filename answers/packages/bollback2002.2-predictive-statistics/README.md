# Conditional posterior predictive tests for phylogenetic partition rates

Outcome for **bollback2002.2**. Bollback suggested using targeted posterior predictive statistics to detect rate differences across data partitions in the Conclusions on p. 1179. [Original formulation](https://doi.org/10.1093/oxfordjournals.molbev.a004175)

When the null gives independent columns with one common pattern law, the pooled pattern counts give a multivariate hypergeometric predictive distribution for partition labels. This yields an exact conditional test for every shared tree and substitution parameter. The paper gives a directional score that maximizes local conditional power for the prior-marginal relative log-rate alternative. It also gives a one-pair mismatch test that is consistent against every fixed scalar rate difference under a shared stationary reversible tree with a positive path between the tips.

PuMA already implements general multinomial posterior predictive checks, and Brown's tree statistics and Rodrigue and colleagues' mapped-substitution variance give targeted precedents. The draft applies conditional prediction to equality of partition rate multipliers, with the direction defined from the branch-scale derivative. [PuMA, Methods and Table 1](https://doi.org/10.1093/bioinformatics/btn651) · [Brown 2014, Test Statistics](https://doi.org/10.1093/sysbio/syu002) · [Rodrigue et al. 2006, Predictive Substitution Mapping](https://doi.org/10.1093/molbev/msl041) · [Bayarri–Berger, equations 10–11](https://doi.org/10.1080/01621459.2000.10474309)

The null requires exchangeable complete columns within each set being shuffled. Rates have the stated interpretation when the non-rate parameters are shared. Unknown site dependence, nonoverlapping taxon sets and nulls with freely changing nuisance parameters require additional assumptions.

## Paper and verification

- [PDF](docs/paper.pdf) and [TeX](docs/paper.tex).
- Run python 3 with the standard library from this directory to reproduce the [finite references](checks/finite_check.py). The script checks 304 table masses by enumeration, 170 permutation variances, 680 exact or conservative conditional level comparisons, and 360 prior-marginal derivatives by rational interpolation. For the mismatch test it reports exact binomial power and size as rounded decimals.

  ~~~sh
  python3 -B checks/finite_check.py
  ~~~

## Draft Lean and Palomar source

The [definitions](lean/PartitionRates/Defs.lean) and [statements](lean/PartitionRates/Main.lean) cover uniform conditional and predictive laws, table masses, randomized level, finite-prior derivative and local power, permutation variance, the spectral mismatch formula's monotonicity, the finite tail bound and consistency for distinct Bernoulli means. The paper derives the spectral representation from a reversible generator and allows priors with justified differentiation under the integral. Lean states the spectral-sum step and the derivative for finite prior support. It states consistency for any sequence of group sizes diverging individually, which is what the proof uses.

All ten Lean proof bodies remain unfinished. The definitions contain no placeholders and no axioms were added. The source pins Lean v4.37.0-rc1 and Mathlib at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8. Lean and Comparator compilation were deferred. [Standalone Palomar source](palomar-source.zip) · [SHA-256](palomar-source.zip.sha256) · [Statement mapping](lean/palomar/PartitionRates/formalization.yaml)

Jonathan P. Bollback posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the argument and prepared the finite checks and draft formalization with AI assistance.
