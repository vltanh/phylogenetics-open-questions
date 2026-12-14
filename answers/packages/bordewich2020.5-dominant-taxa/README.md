# Dominating representatives for dense rooted triplet reconstruction

[Theorem 5 and Corollary 6](docs/paper.pdf) give partial answers to [the Dagstuhl construction problem](../../../questions/bordewich2020.5.json) and [the Newton Institute decision problem](../../../questions/steel2007-challenges.1.json).

The minimum network level of a dense positive triplet table is the maximum over induced factors. A failing factor certifies infeasibility on at most d original labels. Recomputing dominating representatives on each restriction gives an optimal decomposition width d regardless of split order or ties. The exact constructor runs in polynomial preprocessing time plus n times 2^{O(d log d)}. Width is unbounded at level one. Fixed-parameter tractability in level alone remains open.

## Running the constructor

Use distinct integer labels and at least one triplet per set of three labels. A row `[a,b,c]` denotes `ab|c`. The table is positive, so unobserved resolutions are permitted. A different switching may witness each row.

```sh
python3 -B decompose.py --exact <<'JSON'
{"taxa":[0,1,2,3],"triplets":[[0,1,2],[0,1,3],[0,2,3],[1,2,3],[1,3,2]]}
JSON
python3 -B checks/verify.py
```

`width` and `factors` describe the globally marked hierarchy. `adaptive_width` and `adaptive_factors` use the current restriction at each split. Each factor gives the original labels in each part and the induced table on its representatives. The order of the factors permits grafting from the leaves up.

`optimal_network` contains the root, directed arcs, leaf map and minimum level. Compare this level with the desired cap. By default the solver handles all terminal tables of order at most four and every level-one instance. A `null` witness means a larger terminal table needs further search. The `--exact` option enables exponential search there. See [the algorithm](docs/paper.tex) for the recurrence and cost bound.

## Verification

Lean proves the cap equivalences for the marked hierarchy and every adaptive split, the obstruction bounds, optimality of greedy splitting, comparison with static width, the level-one barrier and the three-label optimum for binary networks. The paper supplies the example separating the widths, algorithmic complexity, literature and executable construction.

The [Solution](lean/palomar/DominantTaxa/Solution.lean) lists the formal conclusions. [Factors](lean/DominantTaxa/Factors.lean) treats the marked tree, [Greedy](lean/DominantTaxa/Greedy.lean) the split order and [Comparison](lean/DominantTaxa/Comparison.lean) the width bounds. [Three](lean/DominantTaxa/Three.lean) gives the local optimum and [Barrier](lean/DominantTaxa/Barrier.lean) the unbounded family. [Sources](docs/sources.md) relates the graph definitions to the problem. The independent Challenge has statement placeholders. The audit checks the library and Solution.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The [checks](checks/verify.py) cover every dense four-label table. They decode each output switching, extract undirected blocks, compare against root forks, cycles and a separate forward enumeration of networks at cap two, and enumerate possible split choices. Larger fixtures test the width gap, unbounded width, nested composition and exact search.
