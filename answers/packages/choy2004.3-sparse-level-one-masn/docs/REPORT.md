# Scope and agreement conventions

The [catalogue question](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/choy2004.3.json) refers to the running time of the level-one recurrence in [Choy, Jansson, Sadakane and Sung](https://doi.org/10.1016/j.entcs.2003.12.009). Its topological interpretation uses suppression after deleting edges. [Jansson and Sung, Section 1.1 and Lemma 9](https://www.df.lth.se/~jj/Publications/nested12_NTTCS2008_corrected.pdf) give this convention and the reduction to an agreement tree. The direct-subgraph reading without suppression after deletions can give a smaller optimum even for a triangle and a cherry. The [paper](paper.pdf) separates these objectives. The claimed bound concerns topological agreement.

## Mathematical domain

Networks are finite rooted simple directed acyclic graphs with outdegree at most two and nonroot indegree one or two. A vertex of indegree and outdegree one is excluded. Labels correspond bijectively to the leaves, with both inputs using the common integer alphabet. A unary root, a hybrid leaf and a hybrid with two children are allowed.

`Network.LevelOne` requires at most one network hybrid per undirected simple cycle. `Network.BlockLevelOne` requires that two galls with two common vertices have the same sink. The latter condition suffices for the worst-case result and permits an upper sink to be a lower split. The strict implication is a Lean theorem. The paper derives the gall condition from the block definitions in the original paper and [journal version](https://doi.org/10.1016/j.tcs.2004.12.012). The common-subnetwork reduction, block interpretation and padding argument for unequal alphabets are outside Lean.

## Scope of verification

The [formal proofs](FORMALIZATION.md) start at the switched-tree objective with the graph and gall hypotheses. A valid trace avoids the trimmed sink. Disjoint child regions allow its parent choices to be combined without introducing extra retained leaves. Every solution of the compressed update equations yields optimal scores at all state pairs, with an attained witness at the roots. The proof establishes a solution by restricting the optimum to retained cells, then proves uniqueness of the lookup by induction on dependency order.

The integer charge counts input vertices, proposed local pairs including duplicates, retained scores and side-table slots. For stride $b=\lfloor n^{1/3}\rfloor+1$, the bound is $Q^3\le6464^3 n^5$. The formal sparse transcript counts visits, child loads, reversed arcs and stored entries. The deterministic word-RAM bounds follow in the paper from local descriptor construction, bounded-degree search, array stamping, witness sharing and the choice of stride. The code, machine operations, asymptotic notation and interleaving of the algorithms are outside Lean. In particular, the noncomputable sets in the mathematical definitions do not specify an implementation by enumeration.

The [executable](../checks/agreement.py) assumes a valid graph with child-first vertex indices and uses integer-indexed arrays. Its full-table routine and expansion iterator are test oracles and are unnecessary for a single agreement query. The exhaustive tests have exponential cost and use small instances.
