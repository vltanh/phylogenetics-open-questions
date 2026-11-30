# Proper concentration hyperpriors for Bayesian concordance analysis

**Question:** `ane2007.1`, Ané et al. (2007), *Bayesian Estimation of Concordance Among Gene Trees*, Discussion p. 421. The authors suggest learning the concordance concentration `α` using a noncommittal hyperprior in the second-stage MCMC.

**Status: partial, with a complete normalizer criterion for the finite-topology model.** This package supplies an explicit proper concentration model and update; it does not select a uniquely objective hyperprior or prove faster mixing.

## Results

For any finite collection of gene-topology likelihoods, let `d` be the least number of first topology appearances after the first gene among positive-likelihood gene-to-tree maps. This equals one less than the minimum number of topologies needed to meet every gene's likelihood support.

- The marginal likelihood is bounded by positive multiples of `α^d` on `(0,1]` and positive constants on `[1,∞)`.
- For every nonnegative measurable hyperprior `h`, the posterior normalizer is finite exactly when both `∫₀¹ h(α)α^d dα` and `∫₁∞ h(α)dα` are finite. A finite normalizer is positive exactly when `h` has positive support measure.
- If one topology has positive likelihood for every gene, posterior integrability is equivalent to hyperprior integrability. This includes strictly positive likelihood matrices. Flat and log-uniform concentration priors always fail the tail test.
- A uniform prior on normalized pairwise concordance `ρ=1/(1+α)` induces the proper prior `(1+α)^(-2)`.
- A finite-base auxiliary update uses `n` Bernoulli decisions and a constant number of Gamma/Beta draws. Its latent table total can exceed the number of occupied topologies; replacing it by that number changes the posterior.

The endpoint theorem is a classification for all nonnegative measurable hyperpriors, including structural zeros and singular endpoint behavior, not a finite-data example.

## Files

| Item | Location |
|---|---|
| Manuscript | `docs/paper.tex`, `docs/paper.pdf` |
| Explicit finite-topology definitions | `lean/ConcordanceAlpha/Defs.lean` |
| Source-reviewed proof draft | `lean/ConcordanceAlpha/{Bounds,Propriety,Sampler,Main}.lean` |
| Paper-to-Lean map | `THEOREM_MAP.md` |
| Independent exact checker | `checks/verify.py` |
| Concentration sampler | `checks/alpha_sampler.py` |
| Standalone Palomar statements/proofs | `lean/palomar/ConcordanceAlpha/{Challenge,Solution}.lean` |
| Comparator and metadata | `lean/palomar/ConcordanceAlpha/{comparator.json,formalization.yaml}` |
| Review and reproducibility record | `VERIFICATION.md`, `RESEARCH_NOTES.md` |
| Submission archive and instructions | `submission.zip`, `PALOMAR_SUBMISSION.md` |

## Reproduce

```bash
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
# Optional illustration, not a convergence certificate:
python checks/alpha_sampler.py
# After obtaining the pinned Lean/Mathlib toolchain:
cd lean
lake build
lake env lean scripts/Audit.lean
```

Compilation was not required by the task and has not been run. The 15 Challenge declarations contain intentional specification holes; the proof library and Solution contain none. Comparator and NanoDa configuration are supplied, but these tools were not executed. See `VERIFICATION.md` for the distinction between source review and kernel verification.

## Prior work and scope

The finite Pólya-urn prior is from [Ané et al. (2007)](https://doi.org/10.1093/molbev/msl170). Concentration hyperpriors and auxiliary-variable methods are classical, including [Escobar–West (1995)](https://doi.org/10.1080/01621459.1995.10476550). [George–Zhang (2000)](https://citeseerx.ist.psu.edu/document?doi=13597a8701a6162b88a2f538fe940722acbfff04&repid=rep1&type=pdf) already investigates posterior propriety in hierarchical multinomial–Dirichlet models. The draft cites these and limits its contribution to the exact latent finite-topology criterion, common-support consequence, and a concentration update for the explicit concordance prior. No claim of exhaustively established novelty is made.

The paper uses the standard Pólya-urn interpretation and Gamma/Beta normalization as background. Its new numbered results are the algebraic and integrability statements present in the Lean draft. The implementation is a concentration step to interleave with gene-to-tree updates; there is no end-to-end BUCKy integration or performance benchmark.
