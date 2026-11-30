# Regularized phylogenetic likelihood without an upper branch-length bound

This directory addresses **`dinh2016.1`**, the request in Section 8 of [Dinh, Ho, Suchard and Matsen (2018)](https://doi.org/10.1214/17-AOS1592) to remove the known upper branch-length bound from their regularized likelihood analysis.

**Question status: Claimed.** The draft supplies both requested ingredients:
uniform likelihood convergence on the entire unbounded-edge domain and
regularizer-imposed bounds on the fitted branches. Together they give
consistency under the original retained model hypotheses. This is a claim to
answer the catalogue question, not a claim of Lean kernel verification.

The [paper](docs/paper.pdf) proves a uniform concentration bound over **all finite candidate branch lengths**, for any fixed irreducible reversible finite-state substitution model. The known positive lower bound on pendant lengths is retained. The proof covers transition matrices, chooses actual finite-length representatives, and keeps polynomial taxon dependence in the likelihood bound. It then supplies existence, localization and consistency for approximate regularized minima.

## Main bound

Suppose each pendant transition entry is at least `c > 0`, there are `n` taxa, `r` states, `K` topology expressions, at most `D` nodes and `E` edge coordinates. For `N` independent sites, any integer `q ≥ 1`, and `ε ≥ 0`,

```text
Pr[ supθ |empirical loss − expected loss| > ε + 4Dr/(cⁿq) ]
    ≤ 2K(q+1)^(Er²) exp(−2Nε² / [n log(1/c)]²).
```

For a fixed CTMC, `c = min entries exp(eQ)` works for **every** pendant length at least `e`: multiply `exp(eQ)` by a stochastic transition matrix. No upper length bound appears. Ordinary binary trees can be encoded with `D = E = 2n−1`. Choosing `q` of order `DN/cⁿ` leaves only its logarithm in the probability bound, preserving polynomial dependence on taxa for fixed `r,c`.

The equal-input refinement, covering F81 and all-state symmetric models, uses `E` fidelity coordinates and improves the mesh term to `2D/(cⁿq)`.

## Consequences and limits

- A continuous nonnegative empirical loss plus a continuous penalty with compact sublevels has a global regularized minimum, even on an unbounded parameter space.
- An `η`-approximate minimum with squared guide-distance penalty lies in the **observable radius** `sqrt((empirical loss at guide + η)/λ)`. This is a certificate for restricting global search, not a polynomial-time global optimizer.
- Every fitted split length has an explicit observable cap. For any feasible reference tree `x0` and any guide `g`, including an infeasible guide, the cap is `w_s(g) + sqrt(d(x0,g)^2 + (empirical loss at x0 + η)/λ)`. A missing guide split has length zero. The simpler radius above takes a feasible guide as the reference.
- Uniform error `bN`, optimization error `ηN`, and vanishing positive regularization `λN` give almost-sure consistency when `2bN+ηN = O(λN)` and the error probabilities are summable. The original regularization schedule works without a prescribed upper cap.
- Consistency permits continuous nonnegative **nonconvex** penalties with compact sublevels.
- Parameter-rate transfer is stated with its required inverse inequality. Optimized BHV constants and the full adaptive-fast-convergence conclusions of the original paper remain outside this package's claims. A uniform inverse bound over arbitrarily long true trees would be false.

The underlying Markov pruning, semigroup lower bound and finite-net probability argument are explicit in Lean. Ordinary graph normalization, CTMC matrix exponential construction, finite topology counts, BHV properness and finite-tree identifiability are cited background interfaces. The [theorem map](docs/theorem-map.md) gives the exact boundary.

## Verification status

**This is a source-reviewed, uncompiled Lean draft.** No Lean elaboration, kernel verification, axiom audit execution, Comparator run or NanoDa run has occurred. No human has reviewed the proof line by line. There are no proof holes or custom axioms in the proof library or Solution. The independent Challenge contains one intentional `sorry` for each of its 33 targets.

Executed checks:

| Check | Result |
| --- | ---: |
| Exact shared definitions and matching library/Challenge/Solution headers | 33 targets |
| Rational pruning versus full hidden-state graph enumeration | 1,056 patterns |
| Whole pattern-law normalization | 32 models |
| Matrix-coordinate Lipschitz comparisons | 924 patterns |
| Stochastic-semigroup floor checks | 1,300 entries |
| Equal-input floor and sharper Lipschitz comparisons | 1,584 patterns |
| Actual-parameter finite-net representatives | 128 cases |
| Confidence calibration and exact mesh inequalities | 18 cases |

The numerical checks corroborate the mathematics; they are not a substitute for the unfinished compilation gate. See [verification notes](docs/verification.md).

## Files and Palomar

The structure follows `fischer2025-perfect.3-fixing-taxon-extremum`:

```text
docs/paper.tex, paper.pdf       manuscript
docs/theorem-map.md             complete paper/formal interface
docs/literature.md              novelty and scope review
docs/verification.md            executed checks and remaining gates
docs/submission.md              package status and submission instructions
lean/UnboundedEdges/            definitions and proof library
lean/palomar/UnboundedEdges/    independent Challenge, Solution, comparator, metadata
lean/scripts/                  definition/signature synchronization and axiom audit
checks/verify.py                independent exact rational computations
```

[Complete submission archive](submission.zip), containing this question directory except the archive itself.

Palomar project path: `dinh2016.1-unbounded-edge-regularization/lean`.
Lean is pinned to `v4.37.0-rc1`; Mathlib to commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with a committed dependency manifest. The metadata enumerates all 33 targets. See the [submission guide](docs/submission.md).

To repeat the executed checks:

```sh
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/verify.py
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Future compilation and submission checks, deliberately **not run** for this draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/UnboundedEdges/comparator.json
```

## Prior work and credit

[Kirichenko, Kelly and Koskela (2025)](https://doi.org/10.1080/01621459.2025.2485359) already remove branch bounds for Bayesian posterior consistency. Their estimator and assumptions differ; that work is credited rather than claimed anew. [Zhang, Dinh and Matsen (2021)](https://doi.org/10.1080/01621459.2020.1778481) study adaptive LASSO while retaining an upper branch bound. The package's contribution is the matrix-coordinate global likelihood bound and its regularized-ML consequences with the pendant lower bound retained.

The-Anh Vu-Le directed the research task. OpenAI Codex developed the argument, wrote this manuscript and proof draft, conducted primary-source review, and ran the independent checks. No endorsement by the original authors is implied. Apache-2.0; see [LICENSE](LICENSE).
