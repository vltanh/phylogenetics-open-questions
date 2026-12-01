# Maximum width of rooted phylogenetic tree shapes

The level width of a rooted tree counts vertices at a given depth. This project resolves the four maximum-width questions in Section 23.5 of Fischer et al. [Question source](https://doi.org/10.1007/978-3-031-39800-1_23) · [Draft manuscript](docs/paper.pdf)

- A binary tree on \(n\) leaves can have width \(2j>0\) at depth \(k+1\) exactly when \(j\le 2^k\) and \(n\ge 2j+\operatorname{wt}(2^k-j)\), where \(\operatorname{wt}\) is binary digit weight.
- Put \(K=\lfloor\log_2 n\rfloor\) when \(n\ge2\). The largest maximum width is \(2\max(2^{K-1},1+G(K,\max(0,n-K-2)))\). \(G(K,b)\) takes the largest feasible bits in descending order, with budget \(b\) and bit costs \(2^{i+1}-1\). Cutting at a widest level and grafting under its frontier gives all maximizing shapes and the exact interval of their possible widest depths.
- Maximum-width arbitrary-arity trees have all leaves at one depth, and their number is recovered by a finite multiset recurrence over that depth. The count for orders \(1,\dots,11\) is \(1,1,1,2,2,4,4,8,9,16,20\).
- A recursive statistic with two coordinates suffices. It carries a code of the complete level profile and its maximum. An eight-leaf binary example rules out computing the parent width from daughter widths and leaf counts alone.

## Verification

| Paper claim | Lean declarations in namespace MaximumWidth |
| --- | --- |
| Theorem 1, exact leaf budgets and depth interval | level_feasible, width_feasible, feasible_depths |
| Theorem 2, explicit binary maximum | binary_maximum, greedy_correct, level_bit_cost |
| Theorem 3, all binary maximizers | maximizing_graft, maximizing_graft_at, maximum_depths |
| Theorem 4, arbitrary-arity maxima and their number | arbitrary_maximum, general_peak, layer_spec, maximizing_shapes_spec, maximizing_shapes_count |
| Theorem 5, recursiveness and scalar counterexample | width_recursion, no_scalar_recursion |

The binary model uses ordered presentations and proves the widths invariant under daughter exchanges. The arbitrary-arity model uses unordered multisets of two or more children. The height bound in that type is bookkeeping. Equidepth shapes are counted at their own leaf depth.

From the [Lean project](lean/), run

~~~sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
~~~

Run the Palomar check in a separate copy of the Lean project with bubblewrap available.

~~~sh
lake env lake comparator --config=palomar/MaximumWidth/comparator.json
~~~

From this directory, run the independent check with

~~~sh
python3 checks/verify.py
~~~

It checks the binary feasibility formula against 38,322 profiles through 20 leaves, checks greedy inversion against binary search through 100,000 leaves, and enumerates 10,551 arbitrary rooted shapes through 11 leaves to check the counts. The LaTeX source recompiles with two runs of pdflatex from the [docs directory](docs/). [Credits](docs/CREDITS.md)
