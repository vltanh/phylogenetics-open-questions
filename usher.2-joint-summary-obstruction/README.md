# Proper marginals cannot determine joint parsimony rankings

**Status: Partial — `usher.2`.** For every batch size **n ≥ 4**, two complete binary alignments have identical site-pattern histograms on **every proper subset of queries**, with the same three-reference backbone, yet reverse the parsimony ranking of two explicit batch extensions. The score gaps are exactly **+1 and −1**, and column repetition makes them arbitrarily large.

This rules out recovering a universal joint score landscape from aggregate single-query BPS vectors, or even from all proper-query histograms. The histograms do not carry common site identifiers; the result does not restrict methods retaining the original alignment. It does not assert that the displayed candidates are global optima or solve the scalable uncertainty problem.

## Four-query witness

Each alignment contains the eight even- or odd-parity binary columns on the four query taxa. Reference states are all zero.

| Query topology | Even alignment | Odd alignment |
|---|---:|---:|
| Comb `(1,(2,(3,4)))` | 12 | 11 |
| Balanced `((1,2),(3,4))` | 11 | 12 |

Both are attached beside the same third reference leaf. Every one-, two- and three-query marginal histogram is identical between the alignments. Adding queries along a common spine extends the reversal to every larger batch.

## Deliverables

| Path | Purpose |
|---|---|
| `docs/paper.tex` | Complete draft and all proofs |
| `docs/RESEARCH.md` | Literature/repository screening, precise novelty boundary and stopped routes |
| `docs/FORMAL_REVIEW.md` | Paper-to-source map and review limits |
| `lean/JointSummary/` | Explicit Fitch/Sankoff trees, parity projection and uniform recurrence proofs |
| `lean/palomar/JointSummary/` | Independent definitions and Challenge, Solution, comparator and metadata |
| `checks/verify.py`, `checks/results.json` | Independent finite verification |

## Verification and scope

- Exact Python checks passed **9 families**, covering n = 4 through 12, **533** proper-projection comparisons, **16,352** full reference-context scores and **1,280** exhaustive ancestral assignments. Independent Sankoff checks cover n ≤ 7.
- The proof library has no `sorry`, added axioms, native decision procedure or hidden mathematical premise. Challenge theorem holes are intentional.
- **Lean source-reviewed; not compiled or elaborated.** No kernel, executed axiom audit, Comparator/NanoDa or Palomar acceptance is claimed. The supplied source is a draft pending these gates.
- The proper-histogram collision is constructed explicitly. The primary no-decoder theorem has no assumed collision.
- The original `usher.2` programme remains open here. History sDAGs and larch already address substantial parts of representing and exploring joint tree ensembles; this package credits them. Parity cancellation itself is prior art, including repository PR #189 on a different object.

Reproduce the finite checks from this directory:

```sh
python checks/verify.py
python lean/scripts/source_audit.py
```

The toolchain and Mathlib commit are pinned exactly as in the requested reference layout. The paper uses ordinary LaTeX. See `SUBMISSION.md` for the Palomar entry points and pending formal checks.

## Remaining work

The most useful next directions are sufficient summaries under explicit low-homoplasy or mutation-tree assumptions, small-site witnesses, and calibrated joint placement methods using the original columns. This construction uses exponentially many sites and makes no biological stochastic-model assumption.

The-Anh Vu-Le directed the work. OpenAI ChatGPT agents developed the proof, code and manuscript; no human review is implied. Apache-2.0, as in the parent repository.
