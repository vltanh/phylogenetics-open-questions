# Deletion budgets and induced arc preservation

[Gramm, pp. 138–139 and 153](https://d-nb.info/973911271/34#page=167) asks for the crossing versus nested and crossing versus crossing cases. [Blin, Jiang and Vialette, Theorem 1](https://doi.org/10.1007/978-3-642-34109-0_14) give the nested subroutine. [Marx and Schlotter](https://www.cs.bme.hu/~dmarx/papers/marx-schlotter-wg2010.pdf) consider deletions from a target word. [Chitnis et al., Sections 2 and 3](https://pure-oai.bham.ac.uk/ws/portalfiles/portal/84876141/15m1032077.pdf#page=9) develop recursive separations and the path argument for label cover. Here the constraints remain active at exceptional vertices, with separate counters for the deletion and exception budgets in each word.

## Lean correspondence

The permanent position identifiers need only be increasing. Their indices in the active lists give the current ranks. `Realizes` uses a finite set of matched pairs. Sorting by the first coordinate recovers the list in `Alignment`. `Side` includes same-side order and arc tests. `Banded` adds inverse tests and shift consistency across the two words.

`Net` requires each edge relation to be functional on regular labels for each directed test. The undirected instance checks both directions. A connected set in `Net.connected` admits propagation of any property closed under adjacent steps. `Net.block` is a nonempty connected component in an induced subgraph. A key consists of the labels on the boundary and the exact cost vector. In `majority_iff`, each path set includes the source and destination white components. Each exceptional vertex lies in at most its degree many path sets since it is outside the terminal components and the paths are edge-disjoint.

| Target | Paper |
|---|---|
| `crossing_obstruction` | Lemma 1, a crossing forces a deletion |
| `mixed_correct` | Theorem 2, branching with a nested oracle |
| `nested_leaf_charge` | Theorem 2, weighted leaf bound |
| `choice_count` | Lemma 3, displaced mates of a marked arc |
| `cover_reduction` | Theorem 4, equivalent search on expanded words |
| `band_criterion` | Lemma 5, local conditions and global feasibility |
| `labelling_reduction` | Lemma 5 and Theorem 7, exact graph instance and parameter bounds |
| `regular_bound` | Theorem 6, assignments on a connected regular region |
| `contracted_force` | Theorem 6, propagation into a contracted region |
| `patch_key` | Theorem 6, substitution with equal boundary data and costs |
| `shrink` | Theorem 6, restricting exceptions to the union of stored witnesses |
| `blocks_bound` | Theorem 6, components after removing bounded-degree vertices |
| `large` | Theorem 6, order outside the large component |
| `paint` | Theorem 6, size of a sufficient white set |
| `isolate` | Theorem 6, components outside the large white regions |
| `majority_iff` | Theorem 6, votes with bounded path incidence at exceptions |
| `combine` | Theorem 6, assembly and exact cost addition |
| `recursion_work` | Theorem 6, excess size in recursive calls |

Lean proves the crossing obstruction, mixed search and marker reduction with a correct nested oracle, the leaf charge and choice bounds, and the unconditional equivalence with the bounded graph instance. The graph proof includes propagation, boundary substitution, representative bounds, isolation, majority, assembly and recursion size. Flow and coloring constructions, algorithm organization, asymptotic time, the interval cover algorithm and software correspondence are paper arguments.

Challenge contains independent statement placeholders. The axiom audit covers the library and Solution. Comparator checks the registered Solution against Challenge.

## Executable checks

The oracle compares induced subwords with all pairwise arc indicators. The searches are tested at the optimum and just above it where possible, with additional asymmetric budgets. The exhaustive option includes every pair of binary words of length four with all matchings. Separate checks cover long regular regions, gap locations, deleted arc partners, violations in each direction, and minimum crossing covers against submatching enumeration.
