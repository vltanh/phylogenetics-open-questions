# Formalization status

The Lean draft defines candidate edge arms on a finite binary `SimpleGraph`, the graph after one attachment, the fixed correct query trace, and a finite product law over loci. The six targets are unfinished.

| Paper | Declaration | Remaining proof |
| --- | --- | --- |
| Theorem 1 | `balanced_pivot` | Subdivide the candidate edges, choose a weighted centroid and transfer the cut to a degree-three vertex. |
| Theorem 1 | `attachment_quartet` | Exhibit disjoint paths for the chosen representative and for the two representatives in other arms. |
| Theorem 1 | `logarithmic_insertion` | Induct on the count under ceiling-halving. |
| Theorems 1–2 | `fixed_query_certificate` | Induct on the adaptive run with agreement on the truth-dependent path. |
| Theorem 2 | `multilocus_recovery` | Apply the product-measure Hoeffding bound to two rivals at each certified quartet and take the union bound. |
| Theorem 2 corollary | `margin_under_error` | Bound the change of a signed vote on each prediction error. |

The Python representation and empirical measurements are in the manuscript and verifier. Challenge and Solution share the definitions and target types. Lean elaboration and Comparator execution are deferred.
