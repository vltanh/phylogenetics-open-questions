# Critical TKF length moments: an explicit inverse for rooted trees

**Question:** `thatte2006.4`, the equal insertion/deletion-rate direction of Thatte (2006).

**Result:** an explicit population-moment inverse for the critical single-position process with a proper, arbitrary ancestral length distribution of finite second moment. It identifies a nonclock rooted tree and its integrated rate lengths from leaf means, variances and covariances, after reducing unobservable basal stems, unary subdivisions and zero internal edges. The main theorem permits any finite number of leaves. The root is taken at the first branching point.

**Verification status:** reviewed Lean proof draft; **Lean compilation, kernel verification and the Palomar comparator have not been run**. Exact rational checks and independent statement synchronization passed. This package is a partial answer to the source question, not a solution of fragment/TKF92 models or the improper critical alignment measure.

## Main formulas

In integrated rate time, births occur at rate `n + α` and deaths at rate `n`, with the same `α ≥ 0` on every edge. `α = 1` is critical TKF with the immortal link; `α = 0` omits that link. Individual edge rates and durations may differ; only their integrals are identified.

For known `α > 0`, write `m_i`, `v_i`, `c_ij` for leaf means, variances and covariances. Then

\[
C=v_i-m_i^2/\alpha-m_i,\qquad
h_{ij}=\frac{\sqrt{\alpha^2+4\alpha(c_{ij}-C)}-\alpha}{2},\qquad
d_{ij}=\frac{m_i+m_j-2h_{ij}}{\alpha}.
\]

`C` is independent of the leaf, `h_ij` is the mean at the lowest common ancestor, and `d_ij` is the sum of integrated edge rates on the path. Covariance threshold sets recover all rooted clusters. Node means give every edge length; the minimum off-diagonal covariance is the variance at the first branching point.

For `α = 0`, all leaf means equal `m > 0`, and

\[
d_{ij}=\frac{v_i+v_j-2c_{ij}}{2m}.
\]

An empty ancestor is absorbing when `α = 0`, so positive ancestral mean is essential. If a positive `α` is unknown and two leaf means differ, it is identified by

\[
\alpha=\frac{m_i^2-m_j^2}{(v_i-v_j)-(m_i-m_j)}.
\]

The manuscript also proves a deterministic inverse error certificate and gives a direct branching-family/Poisson-immigration justification of all process moments.

## What is formalized

The 15 independent Palomar targets cover the generator identities; uniqueness of the first/second moment ODE solution on nonnegative times; variance conversion and composition; an integral fork-covariance theorem on arbitrary probability spaces; the invariant and exact inverse; the no-immigration inverse and empty-ancestor moment obstruction; unknown-immigration calibration; and inverse error/order bounds.

The formal model keeps its assumptions visible. `MomentCurve` assumes the Kolmogorov moment equations, whose solution is proved. The fork theorem assumes the expectation identities obtained from conditional independence, then proves the covariance identity. `PairHistory` represents root/fork/leaf moment propagation. The CTMC construction, conditional-independence-to-expectation bridge, arbitrary-tree cluster proof, strong-law application and Python refinement are proved or explained separately in the manuscript and are **outside the Lean targets**.

## Files

| Path | Purpose |
| --- | --- |
| `docs/paper.tex` | Draft paper, full mathematical derivations and formal boundaries |
| `docs/paper.pdf` | Rendered paper, when built |
| `docs/source-audit.md` | Original model, later literature, novelty and scope audit |
| `lean/CriticalTKF/Defs.lean` | Generator, moment curves, inverse and pair-history definitions |
| `lean/CriticalTKF/Moments.lean` | Generator, ODE, composition and probability-space fork proofs |
| `lean/CriticalTKF/Main.lean` | Exact inverses, calibration, obstruction and error bounds |
| `lean/palomar/CriticalTKF/` | Independent Challenge, supplied Solution, comparator and schema metadata |
| `lean/scripts/sync_challenge.py` | Exact definition/header synchronization |
| `lean/scripts/Audit.lean` | Axiom-audit commands for future compilation |
| `checks/infer.py` | Exact rational population-moment reconstruction with certified rational square-root enclosures |
| `checks/verify.py`, `checks/results.json` | Executed independent arithmetic and reconstruction checks |
| `checks/example.json`, `checks/example_result.json` | Reproducible nonclock four-leaf example |
| `checks/VERIFICATION.md` | Verification record and limits |
| `submission.zip`, `submission.sha256` | Reproducible submission bundle, when built |

The layout follows the existing `evans2004.2-rate-moment-certificates` package and the repository's Fischer reference layout. Lean and Mathlib are pinned to the same versions as the prior round.

## Reproduce the executed checks

From this directory:

```sh
python lean/scripts/sync_challenge.py --check
python checks/verify.py
python checks/infer.py checks/example.json --bits 80
```

The input uses integer or rational/decimal **strings**, never JSON floating-point numbers. The solver checks exact population moment identities and returns rational interval endpoints. It does not fit noisy sample moments or certify that a proposed root mean/variance comes from an integer-valued distribution. Its arithmetic certification is separate from Lean verification.

Optional future verification, **not executed in this draft**:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The independent comparator is configured in `lean/palomar/CriticalTKF/comparator.json`; no comparator acceptance or external Palomar submission is claimed.

## Scope and prior art

Thatte's [2006 paper](https://doi.org/10.1016/j.mbs.2005.12.025) motivates the equal-rate question. [Metzler et al. (2005)](https://doi.org/10.1007/3-540-27110-4_11) supply the exact critical single-position dynamics. Classical birth–death moments and generic tree reconstruction are credited as background; the proposed contribution is the explicit combined inverse, arbitrary-root extension, calibration and certificate, not a first claim for all critical branching models.

[Xue–Legried–Fan](https://arxiv.org/html/2410.09620v2) omit the immortal link and leave the critical case outside their main joint theorem. The `α = 0` result here addresses their **length/tree component**, not ancestral character strings or substitution rates. [Fan–Legried–Roch (2020)](https://doi.org/10.1007/s11538-020-00801-3) show why full-law identifiability must not be turned into a claim of consistency from a single length observation as sequence length grows. The consistency discussion here concerns independent whole-tree replicates.

Remaining open in this package: fragment insertion/deletion and hidden fragment boundaries; improper alignment measures and conditioned bridges; ancestral character sequences and substitution parameters; arbitrary edge-dependent immigration ratios; unknown basal stems; equal-mean calibration of unknown immigration; and finite-sample guarantees for heterogeneous loci.
