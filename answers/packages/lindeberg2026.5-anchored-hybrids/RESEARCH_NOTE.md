# Source audit

## The question and conventions

[Lindeberg, Alfonsson, Moulton, Scholz and Hellmuth](https://doi.org/10.1016/j.tcs.2026.116114), Section 9, “Underlying Optimization Problems”, ask for a DAG or network with minimum total hybrid count or minimum maximum hybrid count per biconnected component. The paired input adds an incomparability relation. The neighboring questions on vertex minimization and retaining a maximum realizable subset have different objectives.

[Definitions 4 and 49 in the preprint](https://arxiv.org/abs/2511.07965) give the realization tests. The unordered leaf pairs used in the constraints require unique LCAs. The additional diagonals for the first relation have trivial LCAs. A positive reverse path in the raw order relation forces equality. An edge without such a path requires strict descent, and each comparison in the other relation requires incomparable, well-defined LCAs. The raw relations in the reduction are acyclic. The upper bound allows cycles in the input and arbitrary additional incomparability tests.

The source uses single-rooted DAGs for networks, with no binary requirement. A vertex with at least two parents is a hybrid, including at a leaf. It contributes one to the total and one to each block that contains it. The maximum uses indegree in the ambient DAG. The induced-set definition in the [paper](docs/paper.pdf) gives the same maximum as inclusion-maximal subgraphs because adding edges on a fixed vertex set preserves connectivity after deletion. Bridge edges qualify, and isolated vertices have no hybrid cost.

## Relation to earlier results

[Huson and Rupp](https://doi.org/10.1007/978-3-540-87361-7_25) construct networks from cluster systems. [Hellmuth, Schaller and Stadler](https://doi.org/10.1007/s12064-023-00398-w) study the structural connection between clustering systems and networks. [Van Iersel et al.](https://doi.org/10.1093/bioinformatics/btq202) study softwired cluster representation, where parent choices matter. In the anchored construction every reachability test uses the entire DAG. Its lower bounds apply to arbitrary realizations of the LCA comparisons, including ones with additional internal vertices or several roots.

[Ganian, Kanj, Ordyniak and Szeider](https://proceedings.mlr.press/v80/ganian18a.html), Lemma 8 and Theorem 14, relate distinct-row matrix completion to partition into compatibility cliques and encode graph constraints by known diagonal and adjacency entries. A data leaf supplies a binary matrix row in that convention. The prescribed cluster indices supply the columns. The shared membership requirements in the coloring construction make every completed signature mixed and place the required hybrids in a common block. The anchored lower bounds and the simultaneous witness identify these costs with those of LCA realization.

[Garey, Johnson and Stockmeyer](https://doi.org/10.1016/0304-3975(76)90059-1) supply NP-completeness of graph 3-colorability. The reduction uses simple graphs, so a coloring with distinct colors for all vertices gives a realizing network even when the requested budget is too small. The polynomial certificate proof applies independently of the reduction and does not require a coloring or an anchored presentation.
