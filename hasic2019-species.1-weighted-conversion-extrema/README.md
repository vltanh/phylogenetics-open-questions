# The sharp weight cone for LCA reconciliation

**Question:** [`hasic2019-species.1`](../questions.tsv), Hasić–Tannier (2019), weighted duplication–loss–conversion reconciliation.

**Status:** substantial partial answer to the general catalogue question. The sharp uniform LCA region is characterized for arbitrary observed gene topology; an infinite family is solved exactly at every nonnegative weight. The Lean draft is source-reviewed and uncompiled. No Palomar submission or acceptance is claimed.

## Main result: the exact universal weight cone

For nonnegative real duplication, loss and conversion costs `d, l, c`, **every valid gene/species input has a globally optimal LCA loss extension if and only if `c >= d`**. Species trees may have any binary topology and distinct taxa; observed gene trees may have arbitrary binary topology and repeated species labels. All finite source histories compete, including unrestricted hidden duplications and extinct subtrees. Zero and irrational weights are included.

This concerns an **LCA loss extension**, which can refine the canonical reconciliation’s lost leaves into extinct speciation subtrees. The fixed minimum-loss history need not itself be optimal: extending a loss can create recipients for several conversions. The theorem preserves that freedom.

The constructive proof simultaneously decreases three quantities: duplication count `D`, unpaired-loss count `L-C`, and conversion count `C`. The weighted cost is `d D + l (L-C) + (c-d) C`; all coefficients are nonnegative precisely in the stated cone. Literal context edits remove hidden duplications, lower native duplications and remove surplus duplications. Every edit decreases an integer potential measuring duplication locations, so normalization terminates. A separate finite-cost proof establishes an attained global minimum.

## Exact quantitative sharpness

For **any rooted binary species tree on m distinct taxa**, form `G₂(S)` by replacing each species leaf with a two-gene cherry. For **all nonnegative** weights,

**OPT(S, G₂(S)) = min(m d, d + m c).**

A linear-time solver constructs an optimal history and explicit injective same-species pairs. The lower bound covers every finite extended history, not only these two constructions.

Consequences:

- Every discount `c < d`, however small, defeats all LCA loss extensions on some finite input, regardless of `l`.
- At positive costs `(d,l,c)=(1,1,1/m)`, the unrestricted optimum is `2`, while LCA costs `m`. There is no approximation factor uniform in the allowed positive weights.
- At `c=0,d=1`, the exact optimum is `1` while LCA costs `m`, for every species-tree shape and nonnegative loss cost.

Arbitrary-topology optimization outside the cone, a general efficient weighted completion implementation, and hardness remain unresolved here. Do not mark the full catalogue question solved.

## Deliverables

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex): nine pages, ten numbered results and full proof correspondence.
- [Base definitions](lean/WeightedConversion/Defs.lean), [general-model definitions](lean/WeightedConversion/ConeDefs.lean), and [Lean entry point](lean/WeightedConversion/Main.lean).
- [Concrete normalization checker](checks/cone_verify.py), [doubled-family solver](checks/solver.py), and [independent raw-history checker](checks/verify.py).
- [Palomar files](lean/palomar/WeightedConversion/): matching Challenge/Solution, 30 exact targets, Comparator configuration, metadata and official v0.4 schema.
- [Audit](AUDIT.md), [proof correspondence](PROOF_CORRESPONDENCE.md), [remaining work](CHECKPOINT.md), [submission instructions](SUBMISSION.md).
- [Reproducible source archive](submission.zip) and [checksums](SHA256SUMS).

## Reproduction and verification status

```sh
python3 checks/cone_verify.py
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
python3 checks/static_audit.py
python3 checks/package.py --check
```

The concrete checker validates 3,530 primitive edits on 4,010 history/pairing inputs, covering all 12 paired/unpaired orientation and self-pair cases, plus 108,270 exact rational cost comparisons. Separate doubled-family checks cover 6,361 raw states, 40 matching signatures, 240 optimum comparisons and 788 construction witnesses. These finite computations corroborate the universal proofs.

**Lean has not been compiled.** Mathematical review and source comparison were performed, including independent reviews of the concrete rewrites and general LCA/attainment bridge. No kernel or Comparator run, extracted axiom list, or machine-certified Python refinement is claimed. Only Challenge contains intentional proof holes. The proof library assumes no external normalization theorem, reachability oracle or optimization oracle. Source statements and targets match exactly.

Lean/Mathlib is pinned to `v4.37.0-rc1`. [SUBMISSION.md](SUBMISSION.md) gives the unexecuted kernel/Comparator preflight.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex agents developed the argument, manuscript and formalization and performed mathematical/source reviews. Specialist review and bibliographic priority confirmation remain pending. Apache-2.0; see the repository [LICENSE](../LICENSE).
