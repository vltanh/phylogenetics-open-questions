# Which graphs are inclusion-minimal triplet covers?

Catalogue question **huber2017-minimum.1** asks for a characterization of cover graphs beyond minimum cardinality. Given a simple graph on labelled taxa, the subset recurrence in Theorem 2 determines whether at least one unrooted binary tree makes its edges an inclusion-minimal triplet cover. It also yields the number of realizing tree topologies. On six taxa, precisely one graph up to relabelling has a realization above minimum cardinality. It is the complete bipartite graph $K_{2,4}$ with a perfect matching added on its four-vertex side. It has 24 realizing trees. [Original question](https://doi.org/10.1007/s00285-017-1117-6) · [Paper](paper.pdf) · [LaTeX source](paper.tex)

For three parts of the leaf set, collect the graph triangles with one leaf in each part. A split is admissible when this collection is nonempty. An edge is indispensable at this split when all these triangles contain it. The recurrence combines attainable sets of indispensable edges for two smaller leaf sets. The graph passes if some root entry contains every edge. On a given tree this local test follows from the published section criterion. The graph-only recurrence searches over leaf subsets and counts all possible trees, including cases with several triangles at one median. [Fixed-tree results of Grünewald et al.](https://doi.org/10.1016/j.aam.2018.04.002)

## Reproduce

The program takes a JSON graph on standard input. This four-leaf graph has two realizing tree topologies.

```sh
printf '%s\n' '{"taxa":["a","b","c","d"],"edges":[["a","b"],["a","c"],["b","c"],["a","d"],["b","d"]]}' | python3 recognize.py
python3 verify.py
lake exe cache get Mathlib.Tactic Mathlib.Data.Finset.Powerset
lake build
```

The independent checker constructs trees by edge subdivision and tries every individual edge deletion. It covers every simple graph through six vertices, grouping by relabelling at six vertices, and enumerates all 10,395 labelled trees for each of two eight-vertex examples. [Counting program](recognize.py) · [Verification](verify.py)

## Formal scope

`MinimalGraph.realization_iff` proves the graph-only recognition criterion. `minimal_iff` proves the fixed-tree test, and `acceptDecidable` gives a finite decision procedure. Lean checks these results with the pinned Mathlib under Lean 4.37.0-rc1. The counting multiplicities, inclusion–exclusion running time, and sparse specialization have hand proofs in the paper. The Python program implements the recurrence that stores the sets of edges attained by subtrees. [Lean proof](MinimalGraph.lean)
