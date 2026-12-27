# LCA constraints in fixed DAG classes, binary networks and trees

[The manuscript](docs/paper.pdf) addresses the fixed-class question from Section 9 of [Lindeberg, Alfonsson, Moulton, Scholz and Hellmuth](https://doi.org/10.1016/j.tcs.2026.116114). Raw comparisons require strict descent unless a return path in the raw data forces equality. The input may request incomparable LCAs and unoriented comparability. Each singleton and each listed pair must have a unique LCA.

For a fixed class, a finite table of possible descendant leaf sets separates the graph restrictions from the comparisons. Local tests on arcs certify its entries. A complete tuple can query any entry. A decidable graph class containing all phylogenetic trees shows that feasibility can still be undecidable as the leaf set varies.

| Class | Method and output |
| --- | --- |
| Rooted phylogenetic trees | Nested threshold saturation constructs a minimum-height hierarchy. At a prescribed rank bound it gives the coordinatewise greatest feasible ultrametric. |
| Rooted networks with outdegree at most $k$ | A finite cover test gives a witness on distinct nonempty subsets of the leaf set. |
| Binary networks | Use the cover test at $k=2$ and split incoming arcs. On $n$ leaves the witness uses at most $2^{n+1}-2n-1$ vertices. With full support the sharp bound is $n(n-1)+1$. Reticulation stacks and shortcuts are allowed. |
| An explicit family of DAGs | The local test returns a realizing member and the supported LCA markers when feasible. |

## Use

The code requires Python 3.10 or later and uses the standard library. From this directory, run

```sh
python3 code/solve.py examples/mixed-tuple.json
python3 code/solve.py examples/mixed-tuple.json --height 4
python3 code/solve.py examples/raw-fork.json --binary
python3 code/solve.py examples/intervals.json --minimum-binary
python3 code/solve.py examples/fan.json --branch 3
python3 code/solve.py examples/raw-fork.json --family examples/family.json
```

An instance gives distinct string names in `leaves`. The optional fields `R`, `S` and `comparable` contain pairs of labels, each a list of one or two leaf names. Without a mode flag the solver minimizes tree height. The network search is exponential and intended for small inputs. For a finite family, each diagram lists its vertex count `size`, parent-to-child `arcs` on indices from zero through `size - 1`, and a bijection `leaf_vertices` from names to sinks. A network output uses this same representation under `diagram`.

When every pair of distinct leaves occurs in the input, `--minimum-binary` minimizes the vertex count over all feasible profiles. A loop in `R` can name a pair without imposing an order on it relative to other labels. For a fixed admissible profile, test only the named clusters. Each must have at most two maximal proper named subsets and the full leaf set must occur. With $r$ distinct clusters including singletons, the minimum is $2(r-n)+1$. The [interval example](examples/intervals.json) forces the quadratic bound.

The [raw fork](examples/raw-fork.json) admits a binary network and excludes every tree. The [fan](examples/fan.json) admits a tree and excludes every binary network on its leaf set. [Figure 1](docs/paper.pdf#page=2) shows the witnesses.

## Proof and checks

See the [TeX source](docs/paper.tex), [source review](RESEARCH_NOTE.md), [proof map](docs/FORMALIZATION.md), [verification instructions](VERIFICATION.md), [Lean statements](lean/palomar/TreeThresholds/Challenge.lean) and [Comparator configuration](lean/palomar/TreeThresholds/comparator.json). The ranked hierarchy, network constructions, fixed-class characterization and halting reduction are proved in Lean. The worklist implementation and its complexity analysis are separate from the Lean proofs.

The-Anh Vu-Le directed the research. The package is licensed under Apache-2.0.
