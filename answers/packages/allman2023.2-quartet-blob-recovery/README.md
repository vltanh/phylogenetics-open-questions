# Quartet reconstruction and inference limits for outer-labeled planar galled bloblets

The [manuscript](docs/paper.pdf) studies the internal structure of a binary outer-labeled planar galled bloblet on at least four taxa. The method applies at arbitrary level. It rejects impossible displayed-quartet tables and otherwise returns a realization with the fewest hybrid leaves. From a dense indexed table, reconstruction takes $O(n^4)$ time and $O(n^2)$ additional space. The triangulation search itself takes $O(n^3)$ time.

**The output represents a support class.** Hybrid assignments and even the strict level of the generating network can be ambiguous. A family in Theorem 11 has identical displayed unrooted tree topologies for every choice of a hybrid subset containing one designated taxon. The [research note](RESEARCH_NOTE.md) explains the scope of this result for [allman2023.2](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/allman2023.2.json).

## Reconstruct a bloblet

Use Python 3.10 or later from the package directory.

```sh
python3 -B code/run.py checks/six.json
```

This [input](checks/six.json) encodes the quartet support of Figure 1. Its minimum strict level is three. There are distinct minimizers.

For a custom file, provide distinct string labels or distinct integer labels. Include each unordered four-set once. Within each row the codes 0, 1 and 2 pair the first label with the second, third and fourth label, respectively. Row order and the order of labels within each row are arbitrary.

```json
{"taxa":["a","b","c","d"],"quartets":[[["a","b","c","d"],[0,2]]]}
```

The response includes the circular `order`, `hybrid_leaves`, polygon `faces`, undirected `edges` and directed `hybrid_arcs` oriented from parent to hybrid. Leaf vertices numbered from zero to $n-1$ follow `order`. Triangle vertices follow them in face order. The final vertices are hybrids in increasing order of their leaf positions. The integers in each face instead index polygon gaps. Gap $2i$ precedes taxon $i$ in circular position, and $2i+1$ separates its copies if hybrid.

Use `--level 1` or `--level 2` to search only that strict level. These modes return `order`, `hybrid_leaves` and `chord_gaps`, encoding a cycle or a cycle with the indicated chord. Each chord endpoint is located by a neighboring pair of labels.

## Estimate quartet support from gene-tree counts

A count input reports occurrences of codes 0, 1 and 2 in that order. All rows must have the same positive locus total $m$.

```json
{"taxa":["a","b","c","d"],"counts":[[["a","b","c","d"],[42,4,54]]]}
```

A resolution is selected if its count exceeds the row minimum by more than $t$. The default threshold is $\lceil\sqrt{m(1+\lfloor\log_2 m\rfloor)}\rceil$. Use `--threshold` with a nonnegative integer to specify a different value. In the displayed-tree model, `--threshold 0` records every observed resolution. In coalescent models even unsupported resolutions can occur. See the population assumptions and error bounds in Section 7. Sampling noise can cause rejection or an accepted representative of a different support class.

## Plan independent displayed-tree sampling

For the displayed-tree model with exact unrooted tree topologies, let $δ$ be a lower bound on **every positive quartet probability**. This parameter concerns the quartet distribution. A parental inheritance probability alone need not supply it. At error tolerance $α$ the minimax locus requirement for support recovery is $(\log(n/α)+O(1))/(-\log(1-δ))$ for $0<δ≤1/3$ and $0<α≤1/2$. Section 8 proves the upper bound from the linear number of splits and the lower bound by independent rare choices. The rate is specific to displayed trees.

For a hundred attachment taxa, margin $1/20$ and error tolerance $1/20$, the exact rational tests give a necessary lower bound of 120 loci and a sufficient upper bound of 189. Run the calculator with the number of taxa, margin and tolerance in that order.

```sh
python3 -B code/loci.py 100 1/20 1/20
```

## Verification

The [proof map](docs/FORMALIZATION.md) distinguishes the Lean theorems on the expanded tree and triangulations from the paper's embedding argument. [Verification instructions](VERIFICATION.md) cover graph tests, the seeded sampling experiment, Lean, the declaration audit, Comparator and the [standalone archive](palomar-source.zip) with its [checksum](palomar-source.sha256).
