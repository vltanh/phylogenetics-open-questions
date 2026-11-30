# Exact incremental super-quartet aggregation

**Status: Partial.** The exact score-query and aggregation result is **Claimed**.
The complete cost and practical performance of continuous likelihood optimization remain open.
Lean is a reviewed proof draft and **has not been compiled**.

This addresses `wang2007-global.1`, the 2007 request to reduce the fifth-order cost of
[Wang et al.'s super-quartet algorithm](https://doi.org/10.1142/9781860947995_0014).
It preserves every score, source confidence value, tie rule and greedy merge.

## Result

For every `n >= 4`, with immutable component trees and deterministic quartet-local scores:

| Method | Exact quartet-oracle calls | Aggregate working memory |
| --- | ---: | ---: |
| Full recomputation | `C(n+1,5)` | `O(n²)` |
| Active score cache | `B = C(n,4) + C(n-1,4)` | `O(n⁴)` |
| Recompute destroyed scores | `2B - 1` | `O(n²)` |

Both incremental methods use `O(n⁴)` aggregate arithmetic. A score call computes the
three normalized split weights; it may invoke three separate likelihood optimizations.
The cost and workspace of this oracle are separate. Component branch lengths can be
reoptimized within each quartet; the component **topology**, data, model and optimization
rule must remain fixed. Global parameter changes require cache invalidation.

In the independent positive normalized-weight oracle model, any transcript determining
every greedy decision needs at least `B` distinct keys in the worst case. The cached
implementation attains this bound. This is a lower bound for the complete merge trace,
not for final topology alone or for an algorithm exploiting likelihood-specific relations.

The supplied [paper](docs/paper.pdf) gives the full proofs and limitations.

## What makes the update exact

After merging `a,b` into a fresh component `c`, retain quartets entirely on the other
components. Subtract the six pair contributions of every quartet containing `a` or `b`,
then add the contributions of each new quartet containing `c`. This equals full
recomputation by a finite-sum identity. Actual valid execution costs are proved from
cardinalities along the merge sequence; they are not assumed to equal the closed sums.

Caching scores at birth costs one call each. Recomputing their scores at destruction
costs one additional call each, except for the single quartet at the final scored stage.
At `n=12` the counts are 1,287, 825 and 1,649 respectively: the small-memory option can
make more calls at small sizes. These counts are not wall-clock benchmarks.

## Files

- [Manuscript](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Reference implementation](checks/superquartets.py): full, cached, and quadratic-memory
  variants with an external score callback. Diagnostic traces are opt-in.
- [Exact checks](checks/verify.py) and [results](checks/results.json).
- [Lean definitions](lean/SuperquartetCache/Defs.lean), [update/count proofs](lean/SuperquartetCache/Main.lean),
  [positive oracle adversary](lean/SuperquartetCache/Adversary.lean), and
  [execution/transcript proofs](lean/SuperquartetCache/Execution.lean).
- [Paper-to-Lean map](docs/statement-map.md), [source and novelty audit](audit.md),
  and [category-wide selection audit](selection-audit.md).
- [Independent Palomar package](lean/palomar/SuperquartetCache/) and reproducible submission archive.

## Verification performed

Source/mathematical review and exact executable checks passed:

- 161 local transition cases;
- 96 seeded exact-rational runs, comparing all 624 scored stages across three algorithms;
- 10 all-uniform tie runs;
- 2,976 strictly positive adversary cases;
- three full literal CFN runs on a five-taxon, two-site alignment, maximizing every edge
  over `{1/20,1/5}` separately for each quartet topology.

The CFN check is a finite-grid integration test, not a continuous-ML implementation.
No proof holes or new axiom declarations occur in the proof library or Solution source.
Intentional holes occur only in Challenge targets. Shared definitions, target signatures,
metadata and archive contents are checked by the supplied script.

**Not run:** Lean compilation, kernel axiom audit, Comparator, NanoDa, or a Palomar
submission. No kernel-verification or acceptance claim is made.

## Reproduce

```sh
python3 checks/verify.py
python3 checks/audit_package.py
cd docs
latexmk -pdf paper.tex
cd ../lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/SuperquartetCache/comparator.json
```

Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
are pinned as in the reference layout. The Palomar project path is this directory's
`lean/`. Future checking may reveal elaboration errors in the draft.

## Prior work and remaining work

The 2007 source defines the procedure and cost direction. Memoization, incremental
sums and oracle adversaries are standard tools. Searches found no earlier repository
attempt on this question and no stated literature result with these exact counts.
The authors' related 2010 integrative-system paper was available only at abstract level;
publication-priority review is therefore incomplete. This is recorded explicitly in the
manuscript and audit, rather than presented as exhaustive novelty certification.

Next steps: integrate a deterministic continuous-likelihood solver, benchmark on the
source's data, and study certified approximate scores or global-parameter cache invalidation.
The heuristic's statistical accuracy and global ML optimality are not established here.

The-Anh Vu-Le directed the work. OpenAI Codex (GPT-6 Astra Pro) wrote the mathematical
argument, source, proof draft and manuscript, with an independent agent review. No human
line-by-line proof review is claimed. License: Apache-2.0, as in the repository.
