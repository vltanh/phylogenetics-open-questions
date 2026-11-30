# Positive GTR score bounds and geometric ergodicity

**Question:** `spade2020.3` — geometric ergodicity of the branch-length RWM sampler under GTR.

**Catalogue status: Partial. Scoped mathematical result: Claimed.**

**Lean status:** complete proof-source draft for the numbered analytic certificates; source-reviewed, **not compiled or kernel-verified**.

The result gives an explicit uniform bound on the log-time derivative of a positive GTR transition probability. That bound implies geometric ergodicity for a full-update RWM sampler on log branch lengths with a nondegenerate Gaussian prior, fixed topology and fixed substitution parameters. It also handles arbitrary fixed joint mixtures of nonnegative site and edge rates, including fixed GTR+I+Gamma and dependent rate mixtures.

The exact assumptions of Spade's 2020 sampler could not be retrieved from its accessible publisher preview. Accordingly this directory does **not** claim that the catalogue conjecture has been fully settled. The [research audit](RESEARCH.md) documents this limitation and the existing literature. The 2015 predecessor supplies a relevant log-Gaussian convention but studies a different sampler.

## Result

For a generator with positive off-diagonal entries and stationary distribution `pi`, let

\[
\lambda=\min_{i\ne j}q_{ij}/\pi_j,\qquad
\kappa=\max_i\sum_{j\ne i}q_{ij},\qquad
B=\frac{\kappa}{\lambda\min_j\pi_j}.
\]

Then, for every state pair and `t >= 0`,

\[
|tP'_{ij}(t)|\le B P_{ij}(t),\qquad P(t)=\exp(tQ).
\]

For positive GTR, `lambda` is the least exchangeability. The bound includes time zero and is unchanged by any fixed nonnegative rate rescaling. Products add score budgets; nonnegative sums and integrals preserve them. For `m` sites this gives `|∂_e L| <= m B_e L`.

With log-branch precision matrix `A`, let `a` and `b` be its least and greatest eigenvalues, and let `C = ||A mu|| + m sqrt(sum_e B_e^2)`. At radius

\[
\|w\|\ge\max\{1,2C/a,2M/a\},
\]

the posterior's radial log-score is at most `-M` and its contour cosine is at most `-a/(2b+a)`. The [Jarner–Hansen theorem](https://doi.org/10.1016/S0304-4149(99)00082-4) then gives geometric ergodicity for a symmetric full-update proposal whose density has a positive lower bound near zero. No convergence rate or burn-in bound is supplied.

## Files and formal boundary

| File | Purpose |
|---|---|
| [docs/paper.pdf](docs/paper.pdf), [source](docs/paper.tex) | Six-page paper, assumptions, proofs, literature, and explicit formal boundary |
| [lean/GTRScore](lean/GTRScore) | Seventeen proof-source declarations for every numbered deterministic result |
| [lean/palomar/GTRScore](lean/palomar/GTRScore) | Independent Challenge, Solution, Comparator config, and v0.4 metadata |
| [checks/certificate.py](checks/certificate.py) | Exact rational calculation of `lambda`, `kappa`, and `B` from positive GTR data |
| [checks/verify.py](checks/verify.py) | Independent exact and numerical verification exercises |
| [VERIFICATION.md](VERIFICATION.md) | What was actually checked and what was not |
| [palomar-submission.zip](palomar-submission.zip) | Reproducible submission bundle; execution and submission remain outstanding |

The Lean draft covers Lemma 1, Proposition 2, Theorem 3 and Corollary 4. CTMC semigroup identities, transport through the model likelihood and differentiation under the rate integral, the finite-dimensional spectral theorem, and the Jarner–Hansen Markov-chain theorem are explicit mathematical foundations used by the paper and are **not re-formalized**. The library does not postulate them as custom axioms or assume geometric ergodicity in order to prove it.

The Challenge imports Mathlib only. The Solution copies its plain definitions and identical statement signatures and proves them through the library. Intentional placeholders occur only in the Challenge. The source audit checks exact statement/definition agreement and rejects admissions or custom axioms elsewhere. It does not replace Lean elaboration or kernel checking.

## Reproduce

From this directory:

```sh
python checks/certificate.py
python checks/verify.py
python checks/verify.py --numerical
python lean/scripts/sync_challenge_defs.py
python checks/build_submission.py --check
```

The exact checks use only Python's standard library. The optional numerical checks require NumPy and SciPy. The included example has `lambda = 1`, `kappa = 17/5`, `min(pi) = 1/10`, and `B = 34`.

To compile later, using the pinned Lean/Mathlib toolchain:

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Those Lean commands were **not run**. The `Audit.lean` script is supplied for a future kernel axiom audit. Comparator can use `palomar/GTRScore/comparator.json` from the Lean project root. The bundle follows the repository's `fischer2025-perfect.3-fixing-taxon-extremum` layout.

## Remaining work

Obtain the complete 2020 source and match its exact prior, proposal and state space; independently review and compile the Lean draft; formalize the model-to-certificate transport if a full kernel-checked RWM result is desired. Priors on positive lengths other than the specified log-Gaussian prior, jointly sampled substitution parameters, changing topologies, and site dependence outside the stated latent-rate product model remain outside this result.
