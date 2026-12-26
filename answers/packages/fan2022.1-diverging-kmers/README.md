# Claimed: arbitrarily slowly diverging k-mer lengths suffice

**Question `fan2022.1` — Claimed mathematical result with 15 verified Lean targets.**

For the stationary two-state symmetric substitution model in the source paper,
whole-sequence oriented k-mer multiplicities support universally consistent
leaf-metric inference exactly when **`k_m → ∞`** (fixed `n ≥ 3`). The same
criterion holds for unrooted topology with `n ≥ 4`, and rooted ultrametric
topology with `n ≥ 3`, assuming positive internal edges. Every arbitrarily slowly
diverging sublinear sequence works. The necessity direction uses the published
fixed-k obstruction of Fan, Legried and Roch; the contribution here is the
count-only estimator, finite error analysis, and sufficiency for arbitrary
divergence.

This is a research claim pending external review. The pinned build, axiom audit and default-kernel Comparator all passed.

## Finite guarantee

Let `m` be the sequence length, `2 ≤ k ≤ m`, and let there be `n` leaves. Set

\[
R=\min\{k-1,\lfloor m/2\rfloor\},\qquad L=m-R.
\]

The estimator recovers every squared pairwise correlation
`q_ab = ρ_ab²`. At any tolerance `ε > 0`,

\[
\Pr\left(\text{abstention or some }|\widehat q_{ab}-\rho_{ab}^2|\ge\varepsilon\right)
\le \min\left\{1,\frac{n}{2^{k-1}}+
\binom n2\frac{3/R+4/L}{\varepsilon^2}\right\}.
\]

The finite guarantee applies more generally whenever the full-word single-leaf
marginals are uniform iid bits and the two-leaf marginals are iid correlated
binary pairs. Different leaf pairs may be dependent.

For any fixed finite CFN tree, the correlations determine path distances by
`d_ab = −¼ log q_ab`. Positive internal edges give consistent unrooted topology
reconstruction; ultrametric trees additionally identify the rooted topology.
For two trees with different pairwise correlation matrices, the total variation
distance between their observed spectrum laws tends to one. The asymptotic
claim fixes the tree and the number of leaves; the displayed bound gives the
separate dependence on `n` and tolerance.

## Algorithm using only count vectors

1. Treat each observed k-word as an edge from its `(k−1)`-prefix to its
   `(k−1)`-suffix. Compute the integer imbalance of every vertex.
2. A negative imbalance identifies the final `(k−1)`-word. If all imbalances
   vanish, abstain. This event has probability exactly `2^{−(k−1)}` for each
   uniform leaf, even when the beginning and end overlap.
3. Use the recovered suffix to correct the spectrum's lag sums to the common
   range `A_r = Σ_{i=0}^{L−1} X_i X_{i+r}`, for `1 ≤ r ≤ R`.
4. Compute `(RL)⁻¹ Σ_r A_r B_r` for each leaf pair and clip to `[0,1]`.

The procedure takes oriented multiplicities alone. No original positions,
positional blocks, extra replicates or complete sequence assembly are needed.
Its reference implementation is polynomial in the input sequence length and
number of leaves. It is not claimed to have optimal runtime or small constants
on finite data with very weak correlations.

The API in [`checks/estimator.py`](checks/estimator.py) accepts sparse count
dictionaries: `recover_lags(counts, m, k)` and
`estimate_squared_correlations(spectra, m, k)`. The helper `spectrum` is used only
to construct test inputs. The inference functions never receive the original
sequences. Reversed or reverse-complement-canonicalized spectra, missing words,
counting noise, indels and nonstationary models are outside this result.

## Why averaging works

Each lag product has mean `Lρ²` and variance at most `3L²`. Products at distinct
lags have covariance at most `4L`, because the surviving four-edge character
moments are confined to identical edge pairs or a single rectangle. Thus the
mean-square error of the average is at most `3/R + 4/L`.

The proof never conditions these moments on successful endpoint recovery.
It first proves the iid moment bound, then unions the ideal estimation error
with the boundary failure. This distinction matters because conditioning would
change the sampling law.

## Contents

| File or directory | Purpose |
| --- | --- |
| [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) | Complete draft argument and original-question application |
| [RESEARCH.md](RESEARCH.md) | Repository audit, literature comparison, selection and abandoned approaches |
| [COVERAGE.md](COVERAGE.md) | Exact paper/Lean correspondence and disclosed background interfaces |
| [VERIFICATION.md](VERIFICATION.md) | Mathematical/source review and executable checks |
| [audit/source-question.json](audit/source-question.json) | Original catalogue row |
| [audit/repository-snapshot.json](audit/repository-snapshot.json) | Repository search snapshot and exclusions |
| [lean/](lean/) | Pinned Lean/Mathlib development with full proof bodies |
| [lean/palomar/DivergingKmers/](lean/palomar/DivergingKmers/) | Independent Challenge, Solution, Comparator configuration and v0.4 metadata |
| [palomar-submission.tar.gz](palomar-submission.tar.gz) | Complete submission package with manuscript, source, checks and audit |
| [palomar-submission.sha256](palomar-submission.sha256), [package-contents.json](package-contents.json) | Archive checksum and per-file manifest |

## Verification and formal scope

The proof library derives actual finite probabilities and estimator moments.
It does not assume the advertised covariance, decoder correctness, risk bound
or convergence as a hypothesis. Fifteen independent Challenge/Solution targets
have matching signatures. Core definitions and 25 additional definition/law
construction blocks are copied exactly into the independent Challenge, which
imports only Mathlib. Solution imports the proof library and never Challenge.

The implementation and Solution contain no `sorry`, `admit`, custom axioms,
`native_decide` or `unsafe` shortcuts. Fifteen deliberate `sorry` placeholders
occur only in the independent Challenge. The pinned build and axiom audit passed all 15 targets. Comparator accepted the Solution with Lean’s default kernel. NanoDa was unavailable for local replay.

Exhaustive checks cover 36,868 binary word/length cases, including 4,072 balanced
spectra, 131,964 recovered lag entries, 750 exact covariance cases and 56,875
four-edge classifications. Separate exact product-law and edge-classification
reviews supplement these checks. The tests do not substitute for the all-size
proof. Every rendered PDF page has been visually inspected.

## Reproduction

```sh
python checks/verify.py
python lean/scripts/check_alignment.py
python checks/validate_package.py
python checks/package.py
```

Ordinary LaTeX builds `docs/paper.tex`. The project uses Lean
`v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`,
matching the requested reference layout. The commands for reproducing the kernel and
Comparator checks are in [SUBMISSION.md](SUBMISSION.md).

The remaining scientific questions include noisy/canonicalized spectra,
indel models, optimal finite-sample constants, and efficient regimes where the
number of taxa also grows. They are not included in the claimed resolution.
The original fixed-tree stationary-CFN growth question is claimed answered.

License: Apache-2.0. Research and formalization draft developed with OpenAI Codex
under the user's direction. No external author endorsement or submission is claimed.
