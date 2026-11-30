# Exact weighted reconciliation with gene conversion

**Question:** [`hasic2019-species.1`](../../questions.tsv), Hasić–Tannier (2019), weighted duplication–loss–conversion reconciliation.

**Status: Claimed — exact all-weight computation.** The concrete bounded recurrence is sound and complete for the original unrestricted finite-history model. General polynomial-time optimization or hardness when `c < d` remains open. The Lean draft is source-reviewed and uncompiled. No Palomar submission or acceptance is claimed.

## Exact algorithm at every nonnegative weight

The general frontier algorithm optimizes the original finite-history model, including arbitrary hidden duplications and extinct subtrees. For `m` species and `n` observed gene occurrences, its indexed recurrence uses **O(m n² 2ⁿ)** exact weight arithmetic/comparison operations and returns an explicit history with injective same-species conversion pairs. All three event costs can be zero; the executable uses exact rational arithmetic. The Python reference additionally incurs structural hashing and object-management overhead, so this is not a full Python RAM-time bound.

The finite state space follows from a structural bound: every competitor has a history of no greater cost with at most **2(n−1) duplications**, at most **2n−1 anonymous incoming lineages** at any species cell, and at most **2m(2n−1)−1 history vertices**. This also establishes an attained optimum for arbitrary nonnegative real weights. The history-size bound is proved from actual recipient marking, grafting, pruning and counting; it is not assumed as a search cutoff.

A state records the species cell, the actual observed occurrence frontier, and the anonymous lineage count. Native refinements preserve the given gene topology. Anonymous lineages may be lost, passed into both species daughters, or created by hidden duplications. Exact same-cell pairing gives the transition price. The proof decomposes arbitrary histories and reconstructs a literal history for every recurrence schedule.

When **conversion cost `c >= d`**, the sharp LCA theorem fixes the native frontier. The algorithm then uses **O(m n²)** arithmetic operations and cap `n`, optimizing extinct loss extensions as well as pairings. Both operation bounds are paper-level analysis; no Lean runtime theorem or Python-to-Lean refinement is claimed. Polynomial optimization or hardness for general inputs when `c < d` remains open.

### Run the exact solver

```sh
python3 checks/frontier_solver.py checks/frontier-example.json
```

The example uses species tree `[0,1]`, gene tree `[[0,0],[1,1]]`, and weights `[4,1,0]`. It returns exact cost `4`, with **3 duplications, 2 losses and 2 conversions**, including a hidden ancestral duplication. The fixed LCA history costs `8`.

Inputs are JSON binary trees with integer species labels and weights ordered as duplication, loss, conversion. Species labels must be unique in the species tree; gene labels may repeat or omit species. Decimal JSON numbers and rational strings such as `"2/3"` are read exactly. The default mode chooses the polynomial LCA-extension algorithm when `c >= d` and the general algorithm otherwise. The Python API also accepts `mode="general"` for comparison.

Histories start at the supplied species root. To use the original paper's convention when observed taxa do not span that root, first restrict the species tree to the subtree rooted at their LCA. Keep missing-species branches inside that subtree. The broader root-origin convention is also covered by the mathematical statements.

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

The doubled family quantifies the cone's sharpness. The new frontier algorithm handles arbitrary gene topology outside the cone exactly, with exponential dependence on the number of observed genes. Its general polynomial complexity remains unresolved.

## Deliverables

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex): fourteen pages, thirteen numbered results, full proofs and exact source correspondence.
- [Base definitions](lean/WeightedConversion/Defs.lean), [general-model definitions](lean/WeightedConversion/ConeDefs.lean), and [Lean entry point](lean/WeightedConversion/Main.lean).
- [General exact solver](checks/frontier_solver.py), [independent frontier checker](checks/frontier_verify.py), and [example input](checks/frontier-example.json).
- [Concrete normalization checker](checks/cone_verify.py), [doubled-family solver](checks/solver.py), and [independent raw-history checker](checks/verify.py).
- [Palomar files](lean/palomar/WeightedConversion/): 50 matching Challenge/Solution targets, Comparator configuration, metadata and official v0.4 schema.
- [Audit](AUDIT.md), [proof correspondence](PROOF_CORRESPONDENCE.md), [remaining work](CHECKPOINT.md), [submission instructions](SUBMISSION.md).
- [Reproducible source archive](submission.zip) and [checksums](SHA256SUMS).

## Reproduction and verification status

```sh
python3 checks/cone_verify.py
python3 checks/verify.py
python3 checks/frontier_verify.py
python3 lean/scripts/sync_targets.py --check
python3 checks/static_audit.py
python3 checks/package.py --check
```

The frontier checker independently enumerates 12,063 raw history states, makes 152 exact optimum comparisons, and validates 292 reconstructed histories and pairings. It also checks 76 cone cases, 32 additional random general/cone comparisons and 32 comparisons beyond the duplication cutoff, and includes an instance requiring a hidden duplication. These computations use literal histories, independently of the recurrence's state representation.

The earlier concrete checker validates 3,530 primitive edits on 4,010 history/pairing inputs, covering all 12 paired/unpaired orientation and self-pair cases, plus 108,270 exact rational cost comparisons. Separate doubled-family checks cover 6,361 raw states, 40 matching signatures, 240 optimum comparisons and 788 construction witnesses. These finite computations corroborate the universal proofs.

**Lean has not been compiled.** Mathematical review and source comparison were performed, including independent reviews of the concrete rewrites and general LCA/attainment bridge. No kernel or Comparator run, extracted axiom list, or machine-certified Python refinement is claimed. Only Challenge contains intentional proof holes. The proof library assumes no external normalization theorem, reachability oracle or optimization oracle. Source statements and targets match exactly.

Lean/Mathlib is pinned to `v4.37.0-rc1`. [SUBMISSION.md](SUBMISSION.md) gives the unexecuted kernel/Comparator preflight.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex agents developed the argument, manuscript and formalization and performed mathematical/source reviews. Specialist review and bibliographic priority confirmation remain pending. Apache-2.0; see the repository [LICENSE](../../docs/LICENSE).
