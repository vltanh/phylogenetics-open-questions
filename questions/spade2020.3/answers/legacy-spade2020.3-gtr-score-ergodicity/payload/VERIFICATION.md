# Verification record

**Status: source-reviewed proof draft, not Lean-compiled or kernel-verified.** No Palomar submission or Comparator execution has occurred.

## Mathematical checks

The proofs were checked for these substantive issues:

- The residual matrix `R = Q - lambda(Pi-I)` is a generator and shares the stationary distribution. Both `Q Pi = 0` and `Pi Q = 0` are used.
- The transition derivative is `exp(-lambda*t) Q exp(tR)`; its diagonal term is represented by differences of probabilities. No derivative of the residual semigroup is dropped.
- The log-time inequality is division-free at `t=0`. Product bounds retain zero factors, which is necessary for invariant-site mixture components.
- A fixed rate multiplier cancels in the log-time score. Arbitrarily large finite rates are permitted because the derivative itself is uniformly bounded by a data-probability certificate; no rate moment is silently assumed in dominated differentiation.
- Gaussian tail cutoffs imply a strictly negative radial inner product, so the contour denominator is nonzero. The sign change from bounding a negative numerator over a positive denominator was checked explicitly.
- The posterior is positive and proper under the stated likelihood and log-Gaussian prior. The paper states the required full-update proposal and the external theorem used.

## Lean source audit

Seventeen canonical declaration signatures and all seven plain shared definitions are copied exactly into an independent Challenge and Solution. `lean/scripts/sync_challenge_defs.py` checks equality and checks for admissions/custom axioms outside the Challenge. The Challenge deliberately contains 17 proof holes. The library and Solution contain none.

Uncertain Mathlib declarations were inspected at the pinned version, including the exponential inequality, `HasDerivAt.fun_finsetProd`, finite product-erasure identity, and Bochner integral inequalities. The source uses ordinary Mathlib tactics and functions. This review cannot rule out elaboration errors; a successful build and kernel axiom report remain outstanding. `lean/scripts/Audit.lean` is provided for that later step. The Comparator permits only `propext`, `Quot.sound`, and `Classical.choice`; the actual dependency closure has not been queried by Lean.

The formalization includes every numbered deterministic lemma/proposition/theorem/corollary. It does not include the CTMC representation, model likelihood transport, dominated differentiation, the spectral theorem application, or the final Markov-chain theorem. These boundaries are printed in the paper and metadata.

## Independent executable checks

`python checks/verify.py --numerical` passed with deterministic seed `20261130`:

| Check | Count |
|---|---:|
| Exact rational positive-GTR generator/reset models, 2–6 states | 60 |
| Exhaustive zero-safe product cases, 0–4 factors | 1,555 |
| Nonnegative weighted mixture cases | 600 |
| Exact rational Gaussian vector/radius cases | 4,050 |
| Invalid GTR inputs correctly rejected | 3 |
| Numerical matrix-exponential entry checks, including time zero | 23,760 |
| Actual three-tip/two-site likelihoods with correlated rate mixtures | 80 |
| Independent finite-difference likelihood-coordinate comparisons | 240 |

The exact checks use Python `Fraction`, not floating-point arithmetic. The optional numerical checks use SciPy's matrix exponential independently of the reset expression, then compare both and check derivatives. The pruning example includes a zero-rate atom and dependent site rates. Its likelihood derivative is independently checked by finite differences. Numerical tolerances are explicit in the script. No finite computation is offered as a universal proof.

`checks/certificate.py` computes the example certificate exactly: `lambda=1`, `kappa=17/5`, `pi_min=1/10`, `B=34`. The calculator validates positivity, symmetry and frequency normalization. It does not estimate a mixing time.

## Paper and package

The six-page PDF was built with `pdflatex` twice, with no unresolved references or overfull boxes. All six rendered pages were visually inspected for clipping, unreadable equations, page breaks, citations and the theorem/declaration table. The final source and PDF agree.

The archive build checks deterministic member ordering, SHA-256 hashes, required files, and the absence of generated caches. The pinned Lean toolchain and complete dependency lockfile follow the reference layout. The source-package checks and manifest are structural checks only; they do not assert that Lean or Palomar has accepted the development.
