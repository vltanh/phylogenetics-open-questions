# Sharp gap inflation and bounded search in a morphing particle swarm

Partial result for [tran2017.1](../../../questions/tran2017.1.json).

The update bounds width and the block search can escape a frozen swarm. The global guarantee requires a complete sweep over the capped alignment space. Fast escape on unrestricted instances and the effect on biological accuracy remain open.

## Result

In Algorithms 9/10, a partially merged prefix is morphed toward the **entire** target gap count, while the unmerged suffix survives. With equal totals, `(1,7)` toward `8` at `r=1/2` becomes `(5,7)`, increasing the gap total from 8 to 12.

For positive `k`-run source vectors summing to `M`, `M ≥ k ≥ 2`, with the common parameter described on page 16, the exact maximum is

\[
M+\left\lfloor \frac{a(M-a+1)}{k}\right\rfloor,\qquad
 a=\min(k-1,\lfloor(M+1)/2\rfloor).
\]

It is attained by `(1,…,1,M−k+1)` at `r=a/k`. With independent random calls, the sharp maximum instead is `2M−1`. A single equal-total run is unchanged.

The replacement indexes gaps by **residue slots** and uses cumulative-floor rounding with a carried remainder. It preserves the underlying sequence, exact endpoints and identical inputs, only uses slots occupied by at least one parent, and rounds each prefix below its rational target by less than one. Two full alignments of widths `W,V` produce a valid alignment of exact width

\[
\left\lfloor ((d-p)W+pV)/d\right\rfloor.
\]

Each blend preserves the cap on initial widths. A row with the same placement in every starting particle stays fixed under blending. To explore beyond this support, use `block_best` on a chosen set of rows or `search` for an interleaved sweep. Both maximize a supplied score. The raw alignments may include all-gap columns. If the objective requires reduced alignments, remove those columns inside the scoring function.

`block_best(rows, indices, score)` fixes the other rows at the current width. For `r` selected rows with at most `s` gaps each it probes at most `(w+1)^(rs)` placements. `search(particles, cap, score, draws)` yields the best alignment retained after each swarm iteration and sweep probe. Each draw supplies the personal, social and final blend parameters as integer pairs `(p,d)` with `0 ≤ p ≤ d` and `d > 0`. Truncating the stream can leave better alignments unexplored.

## Files and use

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact executable mapping](checks/solver.py), [independent finite checker](checks/verify.py), and [receipt](checks/verification.json).
- [Lean definitions](lean/GapBudget/Defs.lean) and [supplied proofs](lean/GapBudget/Main.lean).
- [Prior-work audit](SOURCES.md), [selection record](SELECTION.md), and [review status](REVIEW.md).
- [Project paths](PALOMAR.md), independent [Challenge](lean/palomar/GapBudget/Challenge.lean), [Solution](lean/palomar/GapBudget/Solution.lean), [metadata](lean/palomar/GapBudget/formalization.yaml), [Comparator config](lean/palomar/GapBudget/comparator.json).
- [Submission archive](submission.zip), [source manifest](MANIFEST.sha256), and [archive hash](submission.zip.sha256).

Use Python 3.11 or later with PyYAML and jsonschema.

```bash
python checks/solver.py --demo
python checks/verify.py
python lean/scripts/sync_submission.py --check
python scripts/validate_package.py
```

The CLI reads aligned rows and rational parameters from JSON on standard input.

```json
{"source":["-A-------C","GGGGGGGGGG"],"target":["--------AC","GGGGGGGGGG"],"p":1,"d":2}
```

The output is `----A----C` and `GGGGGGGGGG`. The sparse mapping uses linear work in the input run counts plus parsing and rendering. See [local verification](PALOMAR.md) for the pinned Lean checks.
