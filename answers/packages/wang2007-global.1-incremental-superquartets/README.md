# Exact incremental super-quartet aggregation

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The execution model uses globally fresh component identifiers. The adversary quantifies over positive normalized scores and the queried support set. The score must depend only on immutable quartet components. Refitting scores from ambient data or changing tie behavior can change the trace. The oracle lower bound is distinct from a wall-clock result.

**Status: Partial.** The exact score-query and aggregation result is **Claimed**.
The complete cost and practical performance of continuous likelihood optimization remain open.

This addresses `wang2007-global.1`, the 2007 request to reduce the fifth-order cost of
[Wang et al.'s super-quartet algorithm](https://doi.org/10.1142/9781860947995_0014).
It preserves every score, source confidence value, tie rule and greedy merge.

## Result

For every `n >= 4`, with immutable component trees and deterministic quartet-local scores:

| Method | Exact quartet-oracle calls | Aggregate working memory |
|--- | ---: | ---: |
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

## Verification

The exact checks compare local transitions, rational runs, ties, positive adversarial weights and likelihoods on a finite CFN grid. The grid test optimizes each edge separately for each quartet topology. Continuous likelihood optimization and benchmarks on the source data remain open. See the [audit](audit.md) for the scope of the literature search.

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
`lean/`.
