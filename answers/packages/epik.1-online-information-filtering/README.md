# epik.1 — certified online mutual-information filtering

**Catalogue question:** `epik.1` (2023), EPIK, Section 5: assess phylo-k-mer informativeness during word computation rather than after collecting all branch-specific scores.

**Research status: Claimed (algorithmic). Formalization status: Partial.** The pinned Lean build and axiom audit passed for all 15 finite probability and conditional pruning targets. The mathematical paper and exact-rational implementation cover the logarithmic envelope and ranking algorithm.

## Exact source semantics

- Input: branch-wise ghost probability matrices; all alignments share a length, alphabet, and word size `k`. Branch scores are maxima across **all ghosts and sliding alignment windows**.
- A word is stored only if at least one branch has probability **strictly greater** than `epsilon`.
- **Missing branch scores are imputed as `epsilon`, not zero.** This is how IPK `mif0` actually computes its mutual-information filter (`ipk/src/filter.cpp`, pinned commit `84b65e92abe67b3bbaf04cca32af41d29f25e224`). Natural-log scores differ from the source's base-2 formula by a fixed positive factor only.
- Rank descending by exact source-filter value, breaking ties lexicographically. The DFS top-K and best-first ranked generator produce the same output as full enumeration.

## Result

For each unfinished word prefix the exact products of column minima and maxima bound every branch's finished score. The information functional is convex, nonnegative, degree-one homogeneous, and subadditive. Thus its maximum on a score box is attained at a vertex; small trees use this exact vertex envelope, and larger trees use a sound grouped envelope with at most `2**group_size` terms per group. Prefixes whose upper information bound cannot beat the current cutoff are safely pruned.

An exact comparator uses rational interval bounds on logarithms and a rational-exponent product fallback to decide all comparisons including ties. Mathematical exactness does not imply polynomial bit complexity: the integer powers can be enormous. The best-first generator can stop after K results, or before the first result that exceeds a budget measured in **stored (word, branch, score) tuples**. This is *not* an IPK serialized byte-budget implementation.

## Reproduce

Standard library Python 3.10+:

```sh
python3 checks/verify.py
python3 src/online_mi.py checks/sample.json
python3 lean/scripts_sync.py --check
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
cd docs && pdflatex -halt-on-error paper.tex && pdflatex -halt-on-error paper.tex
```

`profiles[branch][ghost][column][symbol]` contains rational values, e.g. `"3/4"`. Columns must be stochastic. `k` is positive, `epsilon` is nonnegative, `top` is the requested maximum number of top-ranked words, and `tuple_budget` is optional. The code preserves score completeness under zero entries, arbitrary branch count, two or more ghosts, and strict ties.

Exhaustive validation included 90 seeded random inputs, 1,413 prefix boxes, 3,827 completion bounds, 17,284 box vertices, and independently computed top-K and tuple-budget rankings. In a synthetic positive four-branch case at `k=7`, only 22 complete words were evaluated for the top 12 out of 16,384 eligible. This is **not** a measured speedup against the C++ IPK builder; comparing actual wall times, large references, and placement accuracy remains open.

## Package

- `docs/paper.tex`, `docs/paper.pdf`: five theorems with proofs, source distinctions, limits.
- `src/online_mi.py`: exact branch score, convexity certificate, top-K and ranked stream.
- `checks/verify.py`, `checks/results.json`, `checks/sample.json`: independent exhaustive oracle, exact comparisons, examples.
- `lean/OnlineMI/`: generic exact suffix/product and certified pruning proof development.
- `lean/palomar/OnlineMI/`: independent Challenge/Solution, Comparator, v0.4 metadata.
- `PROOF_MAP.md`: exact paper/formalization correspondence, including missing analytic verification boundary.
- `SOURCES.md`, `SELECTION.md`, `PALOMAR.md`: source audit, repository exclusion and handoff.

## Remaining work

The mathematical paper proves the logarithmic convexity result. The Lean source currently proves the **conditional certified-score pruning** and all finite probability-product bounds but **does not formalize that EPIK's logarithmic score satisfies the certificate contract**. This is a formalization gap, not an implicit axiom claiming that the gap has been discharged. It also does not formalize the Python heap or rational-log comparator. Actual IPK C++ integration and source-format-compatible byte budgets remain separate engineering problems. Thus result status is Claimed, while formal proof status remains Partial.
