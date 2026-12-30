# Formal statements for galled completion

[The paper](paper.pdf) uses sample indices throughout. A complete matrix is a function from row and site indices to bits. Its root is normalized to zero. The pair classes in `SongGood` range over the nonzero pairs, so an admissible common class excludes the appended root. A conflict interval is open. The order test compares every left endpoint with every right endpoint in the same component. The finite graph count uses its least site to count each component containing an edge.

| Result in the paper | Lean declaration |
| --- | --- |
| Lemma 5. Distinct row matching | [matching_characterizes_possible_conflict](../lean/LocalCompletions/Pairs.lean) |
| Theorem 6. Independent components | [feasible_by_blocks](../lean/LocalCompletions/Blocks.lean) |
| Theorem 6. Independent components | [optimum_by_blocks](../lean/LocalCompletions/Blocks.lean) |
| Proposition 8. Maximal row types | [feasible_by_row_core](../lean/LocalCompletions/Retractions.lean) |
| Proposition 8. Maximal row types | [optimum_by_row_core](../lean/LocalCompletions/Retractions.lean) |
| Proposition 9. Ordered representatives | [feasible_by_site_runs](../lean/LocalCompletions/Retractions.lean) |
| Proposition 9. Ordered representatives | [optimum_by_site_runs](../lean/LocalCompletions/Retractions.lean) |
| Lemma 7. Pullback of samples and sites | [projection_bound](../lean/LocalCompletions/Count.lean) |
| Proposition 9. Ordered representatives | [dominated_runs](../lean/LocalCompletions/Search.lean) |
| Lemma 10. Assignment enumeration | [fill_unique](../lean/LocalCompletions/Search.lean) |
| Lemma 10. Assignment enumeration | [search_size](../lean/LocalCompletions/Search.lean) |
| Lemma 10. Assignment enumeration | [best_fill](../lean/LocalCompletions/Search.lean) |
| Lemma 1. Ranking directed color classes | [ranking](../lean/LocalCompletions/StarDefs.lean) |
| Lemma 3. Constructing a completion | [star_fills](../lean/LocalCompletions/Encode.lean) |
| Lemma 3. Constructing a completion | [star_good](../lean/LocalCompletions/Encode.lean) |
| Theorem 4. Fixed and free ancestors | [star_equivalence](../lean/LocalCompletions/Main.lean) |
| Lemma 2. Forced graph count | [forced_cost](../lean/LocalCompletions/Main.lean) |

The [interface](../lean/LocalCompletions/Defs.lean) fixes the definitions used by both [Challenge](../lean/palomar/LocalCompletions/Challenge.lean) and [Solution](../lean/palomar/LocalCompletions/Solution.lean). The former states the comparison targets using placeholders. The latter exports the proofs. The [dependency table](paper_routes.tsv) uses the labels in [paper.tex](paper.tex).

## Directed graph reduction

The vertex order specifies the ordinary columns. The greatest point of `WithTop V` is the final site. In `StarRow V`, the constructor `none` represents an actual all-zero sample. The other rows consist of a vertex or a vertex paired with a bit. `TwoAcyclic` excludes nonempty closed walks of monochromatic arcs. A finite vertex type gives a finite ordered site type through the option representation.

[Hub](../lean/LocalCompletions/Hub.lean) forces every spoke for every ancestor and rules out an inner edge under the interval condition. [Decode](../lean/LocalCompletions/Decode.lean) reads raw column colors from a shared class and orders the supports. The converse [construction](../lean/LocalCompletions/Encode.lean) uses the cut immediately before the last site. A graph count of one alone gives no assurance of admissibility.

## Local search

[Link](../lean/LocalCompletions/Link.lean) works with the appended root and applies the four-pattern argument to arbitrary surviving edges. [Pull](../lean/LocalCompletions/Pull.lean) transports admissibility. [Count](../lean/LocalCompletions/Count.lean) maps component minima injectively. The count inequality itself permits an arbitrary site map. Monotonicity is used for the interval test. Mutual maps between partial inputs suffice for optimal transport in [Retractions](../lean/LocalCompletions/Retractions.lean). The finite search is over functions on the set of missing cells. The optimum need not be unique.

Lean proves the directed graph reduction in both directions for fixed and free ancestors, the forced graph count, the projection bound, additive optimization, row and column compression, and the exact size and attainment of the assignment search. The published complete-data criterion and network constructor, source NP-completeness, polynomial resource bounds and Python implementation are external.

The complete-data inputs are [Song, Corollary 1](https://people.eecs.berkeley.edu/~yss/Pub/nasc4gall.pdf) and [Gusfield, Eddhu and Langley](https://doi.org/10.1142/S0219720004000521). The hardness source is [Bokal et al., Theorem 3.1](https://www.sfu.ca/~mohar/Reprints/2004/BM04_JGT46_Bokal_DigraphCircular.pdf).
