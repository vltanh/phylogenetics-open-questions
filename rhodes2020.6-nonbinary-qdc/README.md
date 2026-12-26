# A sharp confidence cutoff for nonbinary QDC

**Question:** `rhodes2020.6`. **Overall status: Partial. New finite theorems: Claimed.**

This package gives an explicit nonbinary extension of quartet distance consensus (QDC), including a sharp robustness guarantee, a finite-sample calibration, and an implementation that reconstructs genuine polytomies. It follows the layout of `fischer2025-perfect.3-fixing-taxon-extremum`.

## Result

Let the three true quartet probabilities be either `(1/3, 1/3, 1/3)` (star), or a resolved MSC vector whose major–minor gap is `g = 1 − exp(−t)`. If every estimated coordinate is within `ε` of truth, call a resolution exactly when its estimated frequency exceeds `1/3 + ε`.

- A true star is called unresolved.
- Every reported resolution is correct, even when the positive gap is arbitrarily small.
- Every resolved quartet with `g > 3ε` is recovered.
- The constant **3 is optimal** for bounded coordinate errors: at `ε = g/3`, the midpoint between a star and a resolved distribution lies in both error balls. No classifier can always distinguish them.

For `Q = choose(n, 4)` quartets, independent true gene trees, and `m_q` observations of quartet `q`, use

`ε_q = sqrt(log(6Q/δ) / (2m_q))`.

Published Hoeffding concentration and the proved finite union transfer give exact recovery of the whole quartet table with probability at least `1 − δ` whenever every positive gap obeys `g_q > 3ε_q`. Equivalently, it suffices that

`m_q > [9 / (2g_q²)] log(6Q/δ)`

for each resolved quartet. Different quartets may have different sample counts; independence between quartets within one gene is unnecessary. The entire taxon-deletion pattern must be independent of the entire gene-tree sample. Unobserved quartets are not called biological stars.

The recovered table is converted using Rhodes' published nonbinary metric. A star quartet separates **all six pairs with unit weight**, and the additive-tree decoder preserves vertices of arbitrary degree. The paper supplies a shrinking cutoff schedule giving eventual exact topology recovery under the stated published probability inputs.

## Scope and verification

The five main paper theorems have matching Lean proof-script drafts: local recovery, sharpness, finite-family recovery, finite probability transfer, and eventual recovery. **They have been source-reviewed, not compiled or kernel-checked.** The full MSC stochastic process, Hoeffding's inequality, and the graph reconstruction theorem are explicit published bridges outside this formal target. This is why the package remains **Partial** despite completing the ideal-input cutoff construction mathematically.

The work does not claim that a data-derived unresolved call proves a hard polytomy at finite sample size. Global tree recovery requires the margin condition. Estimated-gene-tree bias is not covered.

Exact checks passed **3,027 rational local-error cases** and **all 3,018 nonbinary labeled trees on four through seven taxa**. The tree checks compare two independently constructed metrics and all recovered splits. The unrestricted results are proved symbolically; enumeration is an implementation check.

## Files and reproduction

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Algorithm](algorithm/qdc.py) and [independent checker](checks/verify.py).
- [Research and duplicate-work audit](RESEARCH.md).
- [Verification and statement mapping](VERIFICATION.md).
- [Submission instructions](SUBMISSION.md).
- The `lean/` directory contains the pinned project, proof library, Palomar Challenge/Solution, comparator configuration, metadata, definition synchronization, and axiom audit.

From this directory:

```sh
python algorithm/qdc.py --demo
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/package.py
```

The demo reconstructs a five-taxon star without introducing binary resolutions. Rational frequencies and radii are exact in the core; the convenience statistical calibration uses ordinary floating-point logarithms and square roots.

The archive is prepared for Palomar submission. No external submission, Lean compilation, Comparator run, or NanoDa run is claimed.

## Attribution

Rhodes already proposed the near-equality cutoff and proved the nonbinary quartet metrization. Quartet polytomy tests and sample-size-dependent significance arguments are also established. The contribution is the sharp one-sided radius, explicit heterogeneous-sample calibration, full reconstruction implementation, and matching finite theorem package. See [RESEARCH.md](RESEARCH.md) for the primary-source audit and limits of the novelty search.

The-Anh Vu-Le directed this AI-assisted work. OpenAI ChatGPT agents drafted the mathematics, code, and manuscript. No human review is represented.
