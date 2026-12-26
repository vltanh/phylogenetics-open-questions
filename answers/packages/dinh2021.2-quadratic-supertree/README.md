# Sharp effective-coverage rates for exponential-error supertrees

**Partial answer to `dinh2021.2`.** For the normalized exponential supertree model with fixed finite taxa, a global maximum-likelihood estimator with additive optimization tolerance $\eta_k$ has metric error at most $C\sqrt{(1+\eta_k+\log(1/\delta))/m_k}$ with probability at least $1-\delta$. Here $m_k>0$ is the minimum quartet coverage. A missing-taxon design gives a matching two-point lower rate for bounded tolerance.

The estimator searches all topologies. With bounded tolerance the error is of order at most `1/sqrt(m_k)` in probability. Consistency requires only diverging coverage for this guarantee.

## Argument

Measure separation by the square root of the sum of squared distances between corresponding restrictions. This metric accounts for uneven mask frequencies. The expected log-likelihood loss is at least quadratic in this distance. Centered increments have sub-Gaussian tails on the same scale. Rescaling each mask block by the square root of its frequency gives local nets whose relative covering numbers are independent of the sample size. A dyadic chain on each shell bounds the likelihood gain available to an approximate maximizer.

The lower example changes one pendant edge. Loci that omit that taxon have identical distributions. The remaining loci give bounded total information at separation proportional to the inverse square root of coverage.

## Scope

The bound applies to independent loci with fixed mask-specific scales and the stated observation domains. The fixed-face extension uses full capped orthants. Constants can depend on the truth and taxon set. General error families and computational guarantees for finding a global maximizer remain outside the result.

Lean proves the cap geometry and information inequalities, the independent-product finite-net estimate, the finite chain and shell bounds under explicit increment and approximation hypotheses, and the testing inequalities. The restriction geometry, increment tail calculation, packing, fixed-face argument and statistical application are manuscript proofs.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

| Item | Location |
|---|---|
| Draft paper | [PDF](docs/paper.pdf), [LaTeX](docs/paper.tex) |
| Repository and primary-literature audit | [sources.md](docs/sources.md) |
| Exact paper/source correspondence and review | [ALIGNMENT.md](docs/ALIGNMENT.md) |
| Lean proof modules | [lean/SupertreeRate](lean/SupertreeRate) |
| Independent Challenge/Solution, metadata, Comparator | [lean/palomar/SupertreeRate](lean/palomar/SupertreeRate) |
| Local build and verification | [SUBMISSION.md](docs/SUBMISSION.md) |
| Reproducible submission archive | [submission.zip](submission.zip), [SHA-256](submission.sha256), [manifest](manifest.json) |
| Independent numerical/exact checks | [verify.py](checks/verify.py), [results](checks/verification.json) |

## Reproduction

Use Python 3.10 or newer. The mathematical checker uses only the standard library. Metadata validation additionally uses `PyYAML` and `jsonschema`.

```bash
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/audit.py
python checks/package.py
```

Lean and Mathlib use `v4.37.0-rc1`. The metadata checker requires PyYAML and jsonschema for validation.

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. See [formal coverage](docs/ALIGNMENT.md) and [sources](docs/sources.md).
