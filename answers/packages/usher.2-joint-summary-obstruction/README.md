# Proper marginals cannot determine joint parsimony rankings

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The formal encodings retain all reference taxa and use binary pattern multisets. The compared extensions share the same reference backbone. The obstruction rules out universal ranking based only on proper-subset histograms. It does not imply hardness of joint optimization or identify a generative law for placement uncertainty.

**Status: Partial. `usher.2`.** For every batch size **n ≥ 4**, two complete binary alignments have identical site-pattern histograms on **every proper subset of queries**, with the same three-reference backbone, yet reverse the parsimony ranking of two explicit batch extensions. The score gaps are exactly **+1 and −1**, and column repetition makes them arbitrarily large.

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

- The independent tests compare proper-query projections and scores, using Sankoff recursion and exhaustive ancestral assignments.
- The proper-histogram collision is constructed explicitly. The primary no-decoder theorem has no assumed collision.
- The original `usher.2` programme remains open here. History sDAGs and larch already address substantial parts of representing and exploring joint tree ensembles; this package credits them. Parity cancellation itself is prior art, including repository PR #189 on a different object.

Reproduce the finite checks from this directory:

```sh
python checks/verify.py
python lean/scripts/source_audit.py
```

See [local verification](SUBMISSION.md) for the pinned project and comparison configuration.

## Remaining work

The most useful next directions are sufficient summaries under explicit low-homoplasy or mutation-tree assumptions, small-site witnesses, and calibrated joint placement methods using the original columns. This construction uses exponentially many sites and makes no biological stochastic-model assumption.

Apache-2.0, as in the parent repository.
