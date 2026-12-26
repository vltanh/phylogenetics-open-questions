# Exact core-insertion bounds for weighted quartet inconsistency

**Question:** `gramm2003-consensus.10` — stronger lower bounds and search pruning for minimum quartet inconsistency (Gramm 2003, §6.7, Question 2, p.106).

**Partial result.** The bounds certify topology exclusions for selected supports. Practical speedups on biological data and a general approximation improvement remain open.

## Result

Choose a core of taxa and retain every quartet containing at least three core taxa. For each core topology, independently choose the best insertion edge for every outside taxon. The choices always admit a simultaneous realization in one binary tree, even when many leaves choose the same edge. This solves the selected-support optimization exactly and constructs an attaining tree.

After subtracting each quartet row's minimum cost, omitted costs are nonnegative. The exact selected optimum is therefore a valid lower bound for the full problem. Conditional bounds safely exclude quartet states exceeding a supplied cost budget.

- All four-taxon cores: **O(n⁵)** initialization, **O(n⁴)** storage.
- One arbitrary rational cost-row change: **O(n)** arithmetic updates. Only `4(n−4)+1` core records can change, plus a shared baseline.
- Larger cores form a monotone hierarchy ending at the global optimum.
- Exact global optimization when all nonconstant cost rows contain at least three members of a supplied fixed-size core, with arbitrarily many outside taxa.
- Arbitrary-size weighted example: independent minima give zero; the bound and optimum are **2(n−4)**, with wrong-core conditional cost **M+7(n−4)**.

The optional comparison-heap bound is O(n log n) per update. The reference implementation uses explicit scans for global queries/filtering and does not claim to implement that heap.

## Prior work and novelty

[Gramm–Niedermeier (2003)](https://doi.org/10.1016/S0022-0000(03)00077-1) supplies the exact MQI framework. [Wu–You–Lin (2005)](https://doi.org/10.1007/11557067_6) already supplies conflict-count lower bounds, forced changes, fixed-split preprocessing, hard implications and lookahead. [Cooper et al. (2010)](https://doi.org/10.1016/j.artint.2010.02.001) supplies the general valued-constraint background, and [Mai–Mirarab (2022)](https://doi.org/10.1093/bioinformatics/btab875) supplies prior optimal quartet placement. These results are credited, not claimed as new.

The proposed contribution is the explicit exact core-selected objective and simultaneous attainment, its incremental all-core data structure, and the weighted certificates. The recorded audit found no earlier repository attempt on this question. Historical priority remains provisional; no author endorsement or human specialist review is claimed. See `RESEARCH.md`.

## Files and reproduction

- `docs/paper.tex` and `docs/paper.pdf`: draft research note.
- `lean/CoreBounds/`: literal tree construction, exact finite arithmetic, exclusions, hierarchy, locality, and weighted family.
- `lean/palomar/CoreBounds/`: independent Challenge/Solution and Comparator configuration.
- `checks/core_bounds.py`: usable exact-rational bound, update, filtering and arbitrary-core optimizer.
- `checks/verify.py`: independent rooted-tree/edge-split checker.
- `CORRESPONDENCE.md`, `VERIFICATION.md`, and `RESEARCH.md`: exact scope and evidence.

Run:

```bash
python checks/verify.py
python checks/core_bounds.py checks/example.json
```

Input rows list `taxa: [a,b,c,d]` in ascending order and three rational `costs`, ordered `ab|cd`, `ac|bd`, `ad|bc`. Omitted rows have zero costs. An optional `budget` requests safe exclusions. Costs may be JSON integers or rational strings such as `"3/7"`.

## Verification boundary

The independent checker compares conditional optima and incremental updates against exhaustive enumeration. On the six-taxon example the lower bound improves from 3 to 4, and the optimum is 6.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the Challenge with Lean, NanoDa and verified Con-Ron. See [the correspondence table](CORRESPONDENCE.md) for the scope of the graph interpretation.
