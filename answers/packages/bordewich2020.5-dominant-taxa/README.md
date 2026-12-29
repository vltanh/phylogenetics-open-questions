# Dominating representatives and ordered chains in dense triplet reconstruction

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Questions and literature](docs/sources.md) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

**Partial for `bordewich2020.5` and `steel2007-challenges.1`.** The minimum level of a rooted binary network displaying a dense positive triplet table is the maximum of the minimum levels of induced factors. At each split, a taxon that carries every external observation of its block represents the block. Recomputing these representatives on the current restriction gives the minimum possible terminal width $d$ in any exhaustive split order. An infeasible instance has a failing restriction on at most $d$ original labels.

## Exact construction

The unrestricted optimizer takes $n^{O(1)}+n2^{O(d\log d)}$ time. For a prescribed cap $k$, the constructor runs in

$$2^{O((k+b)\log(k+b+2))}n^{O(1)}.$$

In each terminal factor count the taxa in proper nonsingleton SN-sets and the ordered chains covering the remaining labels. The largest sum is $b$. The algorithm shortens the chains before fitting a top block and restores them on the returned network.

If all displayed but unobserved triplets of a level-at-most-$k$ witness are supported on at most $p$ labels, then $b\le\max(3,5k)+3p$. This gives an algorithm in parameters $k,p$ under the promise in the [paper](docs/paper.tex). Both $b$ and $d$ can grow without bound even at level one. The level-only parameter question and practical performance on unrestricted instances remain open.

## Running the solver

Use distinct integer labels and at least one triplet for each set of three labels. A row `[a,b,c]` requests $ab|c$. Other resolutions may be displayed and each request can use its own switching.

```sh
python3 -B decompose.py --cap 1 <<'JSON'
{"taxa":[0,1,2,3],"triplets":[[0,1,2],[0,1,3],[0,2,3],[1,2,3],[1,3,2]]}
JSON
```

The example has minimum level one. `--cap k` decides feasibility and returns an optimal network on success. `--exact` finds a minimum-level network without a supplied cap. With neither flag, the solver handles every terminal factor of order at most four and all level-one instances. A null network in this default mode means a larger factor needs further search. Only cap mode reports `feasible`. The solver makes no promise about omitted observations and optimizes level without minimizing the total number of reticulations.

The output fields `width` and `factors` describe the globally marked hierarchy. The fields `adaptive_width` and `adaptive_factors` describe the restrictions chosen for grafting. Each adaptive factor records `exceptional_taxa`, `chains` and its local `parameter`. The top-level `parameter` is $b$. A witness in `optimal_network` gives the root, directed arcs, leaf map and level.

The [Lean proofs](lean/DominantTaxa.lean) cover the network decomposition, obstruction and width results, clean representatives, local chain tests and placement lemmas. The [proof map](docs/FORMALIZATION.md) specifies the template assumptions and the boundary between Lean, the manuscript and the [executable](decompose.py).
