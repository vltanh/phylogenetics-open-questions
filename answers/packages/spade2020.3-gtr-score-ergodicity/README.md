# Positive GTR score bounds and geometric ergodicity

**Partial result for `spade2020.3`.** On a fixed tree, full-vector random walk Metropolis on log branch lengths is geometrically ergodic under a nonsingular Gaussian prior and symmetric proposal density bounded below near zero, for fixed positive GTR and for the exact profile over positive four-state GTR generators of unit mean rate. A change of stationary frequencies preserving every flow bounds profile likelihood ratios for bounded moves. The fixed-generator score proof permits fixed joint rate mixtures with positive likelihood.

The assumptions cover the joint proposal and log-length prior in Sections 2.3 and 3.1 of Spade (2020). Section 4.2 reports maximum likelihood estimation during the GTR run. The result covers fixed generators and a chain evaluating the same exact profile likelihood at each endpoint. It does not identify the numerical implementation with that kernel or address estimates depending on chain history.

## Proof

For a terminal state a, put `p_j(t) = P_ja(t)`. Detailed balance makes the weighted mean independent of time. Subtract this mean, multiply by `exp(lambda t)` and add the mean back. The transformed column solves a system with nonnegative off-diagonal coefficients. A minimum principle keeps it in the unit interval and bounds the original score even at time zero.

## Profile likelihood

Maximize over all positive four-state GTR generators with unit mean substitution rate. If a state has stationary mass at least a quarter, subtract one eighth from its mass and renormalize. Preserve the stationary flows by rescaling each generator row. A comparison at the selected state and a bound for shortened transitions control all site factors at once. Taking suprema gives bounded log-likelihood changes under bounded length moves. The paired Metropolis drift ratio tends to one half in the tails.

## Application to fixed generators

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

For positive GTR, `lambda` is the least exchangeability. The bound includes time zero and is unchanged by any fixed nonnegative rate rescaling. Products add score budgets. Nonnegative sums and integrals preserve them. For `m` sites this gives `|∂_e L| <= m B_e L`.

With log-branch precision matrix `A`, let `a` and `b` be its least and greatest eigenvalues, and let `C = ||A mu|| + m sqrt(sum_e B_e^2)`. At radius

\[
\|w\|\ge\max\{1,2C/a,2M/a\},
\]

the posterior's radial log-score is at most `-M` and its contour cosine is at most `-a/(2b+a)`. The [Jarner–Hansen theorem](https://doi.org/10.1016/S0304-4149(99)00082-4) then gives geometric ergodicity for a symmetric full-update proposal whose density has a positive lower bound near zero. No convergence rate or burn-in bound is supplied.

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean proves the backward-equation column bound, score and Gaussian inequalities, single-row comparison under the stated balance and diagonal hypotheses, transition shortening for a nonnegative semigroup with decreasing diagonal, finite product and supremum comparison, and the paired drift limit under normalized log-ratio convergence. The paper supplies the model construction, spectral and likelihood applications, escape-direction and small-set arguments, and applies external ergodicity criteria.

The [paper](docs/paper.pdf) and [source](docs/paper.tex) include a correspondence table. See [research scope](RESEARCH.md) and [verification details](VERIFICATION.md).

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

From the Lean project root, use the pinned versions.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/GTRScore/comparator.json
```
