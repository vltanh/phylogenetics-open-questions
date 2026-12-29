# Choosing subtree distances for recursive pruning in exact tree alignment

For column-additive nonnegative edge costs on a fixed tree with free ancestral strings, restricted subtree alignments give safe caps and exact recursive tables of minimum path costs through cells. A budgeted dynamic program maximizes the packed lower bound at a chosen integer capacity. On weighted stars with fixed leaf count $n\ge4$ and length $m$, a specific triple followed by extensions requires $O_n(m^3)$ grid work while even fractional pair tests leave $\Theta_n(m^n)$ cells. Identical inputs exhibit overhead without any reduction in the final region.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/altschul1989-stars.5.json) · [Published comparisons](../altschul1989-stars.5-recursive-projections/README.md)

## How to choose a subtree

The lower bounds share a budget on each evolutionary edge. A record on an edge specifies how much of that budget each subtree uses. Agreement at adjacent edges gives a single multiplicity for the subtree. With a fee per selected table, a dynamic program maximizes the packed cost bound. If an upper estimate wins, computing only the prices it uses may certify the optimum or identify a better choice.

## Reproduction

Run `python3 -B check.py` with Python 3.10 or later. The checks compare the retained tables with a dense search, compare the budgeted selector with exhaustive enumeration and reproduce the [records](results.json) in Section 5. For each run, `pairs` gives the common grid sizes, predecessor probes and scored arcs summed over pairs. Rows in `direct` and `chain` give joined candidates, grid size after tests, probes, scored arcs and exact cells at the cap. Add the common probes to the sum of the corresponding search probes for Table 1. The selection records give unnormalized scores at capacity two, local combinations tried, requested triples and the corresponding grid work. Leaf numbers start at one in the selection records.

## Verification

[Column restriction](lean/TreeProjection/Column.lean) · [Recursion](lean/TreeProjection/Recursive.lean) · [Selection](lean/TreeProjection/Select.lean) · [Star inequalities](lean/TreeProjection/Diagonal.lean) · [Packing and volume](lean/TreeProjection/Bounds.lean)

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The audit covers the library and [Solution](lean/palomar/TreeProjection/Solution.lean). The independent [Challenge](lean/palomar/TreeProjection/Challenge.lean) contains statement placeholders.

The grid certificate uses potentials and attaining paths. The selection proof uses connectivity of the candidate edge sets, compatible record choices and attainable child maxima. The manuscript supplies the tree interpretation, construction of the dynamic programs and complexity arguments. The finite experiments have a separate executable check.

## Proof map

| Declaration in `TreeProjectionChallenge` | Manuscript or source |
|---|---|
| `route_nn` | Theorem 1, paths and cuts under projection |
| `thru_nn` | Theorem 1, paths and cuts under projection |
| `project_route` | Theorem 1, paths and cuts under projection |
| `project_through` | Theorem 1, paths and cuts under projection |
| `join_route` | Theorem 1, retention and restriction |
| `retained` | Theorem 1, retention and restriction |
| `exact_inside` | Theorem 1, retention and restriction |
| `decomposition` | Section 2, edge loads and projection caps |
| `packing` | Section 2, edge loads and projection caps |
| `exact_cover` | Section 2, edge loads and projection caps |
| `upper_cap` | Section 2, edge loads and projection caps |
| `cap_choice` | Section 2, edge loads and projection caps |
| `restriction` | Section 2, restriction and forward and backward certificates |
| `potentials` | Section 2, restriction and forward and backward certificates |
| `bellman` | Section 2, restriction and forward and backward certificates |
| `exact_table` | Section 2, restriction and forward and backward certificates |
| `intersection` | Theorem 1, intersection and exact recursive tables |
| `exact_region` | Theorem 1, intersection and exact recursive tables |
| `safe_pass` | Theorem 1, intersection and exact recursive tables |
| `recursive_step` | Theorem 1, intersection and exact recursive tables |
| `grid_projection` | Sections 1 and 2, grid steps and safe subtree tests |
| `grid_safe` | Sections 1 and 2, grid steps and safe subtree tests |
| `glue` | Theorem 2, local consistency and maximization |
| `local_load` | Theorem 2, local consistency and maximization |
| `once` | Theorem 2, local consistency and maximization |
| `message` | Theorem 2, local consistency and maximization |
| `maximize` | Theorem 2, local consistency and maximization |
| `lazy_optimal` | Section 3, certifying a choice from upper estimates |
| `target` | Section 3, optimizing a particular projection cap |
| `column_price` | Theorem 3, column charges, range and diagonal |
| `segment_price` | Theorem 3, column charges, range and diagonal |
| `range_bound` | Theorem 3, column charges, range and diagonal |
| `synchronous` | Theorem 3, column charges, range and diagonal |
| `less_unknown` | Section 3, progress with unknown prices |
| `work_test` | Section 5, accounting for preparation |
| `chain_gain` | Theorem 3, packing estimates and volume |
| `signed_cap` | Section 2, signed SP projection cap |
| `dominates` | Section 2, dominance over sums of pair costs |
| `edge_price` | Theorem 3, packing estimates and volume |
| `cube` | Theorem 3, packing estimates and volume |
| `indispensable` | Theorem 3, packing estimates and volume |
| `all_caps` | Theorem 3, individual caps from the packed test |
| `through_value` | Theorem 1, minimum cost at a reported cell |
