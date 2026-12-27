# Bootstrap support from a single chain on cached tree likelihoods

**Question** `waddell2002.2` · **Outcome** Partial original result

Waddell, Kishino and Ota propose using paired empirical variation inside one MCMC run. The draft gives an exact joint chain for a finite set of fitted trees and their cached site likelihoods. It changes a randomly chosen subset of the ordered bootstrap positions, adjusts the existing tree scores by the changed sites, then updates the conditional tree distribution. The index law stays exactly the empirical bootstrap. The tree marginal is the bagged power posterior and approaches the RELL winner distribution with the stated tie rule. The draft also quantifies the statistical dependence induced by refreshing only part of the resample. [Original §3.3, pp. 87–89](https://doi.org/10.11234/gi1990.13.82) · [BayesBag model selection](https://doi.org/10.1214/21-BA1301)

The CFN quartet in the draft gives RELL probabilities \((3/4,0,1/4)\). Every nonnegative scalar power of its fixed-alignment likelihood misses this distribution by at least \(1/8\) in total variation. Using the two-tree bootstrap win chance for an inferior proposal in the specified symmetric chain gives a nonreversible chain and stationary probabilities \((4/5,4/45,1/9)\).

## Run the reference calculation

The Python 3.14.10 replay uses the standard library and exact rational likelihood arithmetic. It accepts a JSON matrix with candidates in rows and sites in columns. Likelihoods are positive rationals. Optional `priors` supplies one positive weight per candidate. The output is the Monte Carlo average of conditional probabilities, printed as decimal values. Use `--power winner` for RELL, select a nonnegative integer for a conditional likelihood power, or add `--include-original` for the original alignment plus resample.

```sh
python -B verification/verify.py
python -B verification/bootstrap_chain.py verification/quartet.json \
  --power winner --refresh 1 --steps 20000 --seed 175
```

Exact verification enumerates the quartet patterns, all four ordered two-site resamples, 45,072 joint flux comparisons, 840 incremental score checks and 70 covariance comparisons. The sample command gives `[0.747, 0.0, 0.253]`. The bound in Theorem 2 quantifies how partial refresh affects Monte Carlo error. Returning a score table for candidates discovered through tree search and re-estimating branch lengths or substitution parameters on each replicate are separate tasks. Overall speed at a fixed Monte Carlo precision remains to be measured.

## Artifacts and credit

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Lean statements](lean/BootstrapChain/Main.lean) and [Palomar manifest](lean/palomar/BootstrapChain/formalization.yaml)
- [Standalone source archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Lean targets v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All fourteen proof bodies contain `sorry`. Lean and Comparator compilation were deferred. A separate Codex agent checked the mathematical argument from the TeX.

The search of open and closed PRs found no package for this ID. Huggins and Miller analyze and implement the bagged posterior with full fits. Their parameter-inference Appendix A.2 reuses an ordinary MCMC run to initialize shorter bootstrap runs. The draft treats the separate cached finite-candidate setting and gives the exact target and dependence there. [Model selection study, Eq. (2) and §5](https://doi.org/10.1214/21-BA1301) · [Parameter inference study, Appendix A.2](https://doi.org/10.1214/24-EJS2237)

Peter J. Waddell, Hirohisa Kishino and Rissa Ota formulated the question. The-Anh Vu-Le directed the work. OpenAI Codex developed and independently reviewed the original draft, reference calculations and Lean outline.
