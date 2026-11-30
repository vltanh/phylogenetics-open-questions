# Coalescent histories of completely balanced trees: the asymptotic constant

**Status: Claimed.** This addresses `disanto2019-enumeration.1`, the ordinary coalescent-history growth question for completely balanced trees. The mathematical proof is complete at the normalized-logarithm and nth-root scales. The Lean proof draft is source-reviewed and **uncompiled**.

Let `B_h` be the completely balanced tree on `n = 2^h` leaves, and let `H_h` count its ordinary matching coalescent histories. The claimed result is

\[
\log H_h=2^h(\log h-\kappa)+O(2^h\log h/h),\qquad
\kappa=\sum_{j\ge1}2^{-j}\log(2^j-1).
\]

Therefore `H_h^(1/2^h)/h → C`, with `C = exp(−κ) ≈ 0.388386111222`. In the taxon count, `log H = n log log n − (κ + log log 2)n + O(n log log n/log n)`. Ordinary balanced histories grow faster than every fixed-base exponential, while much slower than lodgepoles on the `n log n` scale.

## Exact finite result

For all integers `c,t ≥ 0`, set `h=c+t`, `b=2^t`, `z=2^c`, and let `P_t` be the internal-node hook product of `B_t`. Then

\[
(c+1)^{(b-1)z}\le P_t^z H_h\le h^{z-1}(h+t)^{(b-1)z}.
\]

This is the central Lean target, including zero-height boundary cases with `0^0=1`. Independent heaps on the bottom cores inject into actual history maps. Conversely, a history's reverse image depths form a heap and determine its actual edges uniquely along each event's ancestor path. Discarding constraints above the cut gives the upper bound.

Taking `t=floor(log₂ h)` yields the explicit paper-level consequence

\[
\left|2^{-h}\log H_h-\log h+\kappa\right|\le4(t+1)/h
\quad(h\ge4).
\]

The sparse ordinary generating function `Σ_h H_h z^(2^h)` has radius zero. Thus positive-radius singularity methods used for compact histories require a different normalization for this ordinary-history sequence. No impossibility of all generating-function methods is asserted.

## Prior work and novelty

[Disanto–Rosenberg (2019)](https://doi.org/10.1007/s00285-018-1271-5), Sections 4 and 6, explicitly leave this ordinary-history asymptotic open. Their exponential constant near `2.8565` concerns **compact** histories. Rosenberg's extended-history counting recurrence is prior work; our evaluator implements it.

Repository [PR #319](https://github.com/vltanh/phylogenetics-open-questions/pull/319) addresses the maximum over all matching trees with a growing core and caterpillar stem. Its generic concrete definitions and heap lower-bound foundation are reused with attribution. This question fixes the completely balanced shape; the two-sided finite sandwich and limiting constant are new claims. The published growth directory remains unchanged.

Fresh searches found no previous attempt on this question among 405 remote refs and the available 365-PR inventory. Primary-source searches found no later solution. See [RESEARCH.md](RESEARCH.md) for scope, sources and deferred candidates.

## Deliverables

| Path | Contents |
|---|---|
| [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) | Paper, finite proofs, quantitative asymptotic deduction and numerical illustrations |
| [lean/BalancedHistory](lean/BalancedHistory) | Concrete history maps, complete finite proof draft |
| [lean/palomar/BalancedHistory](lean/palomar/BalancedHistory) | 13 matching Challenge/Solution targets, Comparator, official-v0.4 metadata |
| [checks/verify.py](checks/verify.py), [checks/results.json](checks/results.json) | Independent exact enumeration, injection checks, finite inequalities and separate floating illustrations |
| [THEOREM_MAP.md](THEOREM_MAP.md), [VERIFICATION.md](VERIFICATION.md) | Exact formal correspondence and validation boundary |
| [submission.zip](submission.zip), [submission.sha256](submission.sha256), [MANIFEST.sha256](MANIFEST.sha256) | Complete deterministic submission handoff and hashes |

The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`. The Palomar project path is `disanto2019-enumeration.1-balanced-history-asymptotics/lean`.

## Reproduce checks

```sh
python checks/verify.py --output /tmp/balanced-history-results.json
python checks/verify.py --height 8
python checks/package.py
python checks/check_package.py
```

The exact checks use the Python standard library. Package validation additionally uses `PyYAML` and `jsonschema`. The project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Future formal checking can run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`; neither has been run here.

## Verification and remaining scope

The authoring and coordinating AI agents reviewed the mathematical proof and Lean source. Exact checks passed for both injections and the full finite sandwich. The implementation and Solution contain no intentional admissions or new axioms; Challenge has its 13 intended holes. **No Lean elaboration/kernel check, executed axiom audit, Comparator/Nanoda run, human proof review, or external Palomar submission is claimed.**

The finite statements match the paper's numbered theorems and lemmas. The logarithmic expansion, series tail and generating-function radius are explicit analytic consequences in the paper, not separate Lean analysis declarations. A multiplicative equivalent for `H_h`, finer error terms and an alternative useful generating-function normalization remain open here.
