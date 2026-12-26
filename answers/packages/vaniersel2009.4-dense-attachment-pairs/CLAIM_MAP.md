# Claim map

| Manuscript scope | Evidence |
| --- | --- |
| Lemma 1, a common marker order for cut-forest components | Manuscript graph proof. Lean theorem `component_runs` proves the run bound once the intersections with the components are intervals. |
| Lemma 2, all ordered parent-pair scores, including signed weights | Lean `attachment_union` proves the marked-leaf switching identity on a finite graph, including coincident donors. `corners_four_updates`, `rectangle_prefix` and `sum_rectangle_prefix` prove the integer updates used to score pairs. The manuscript supplies the interval geometry and operation count. |
| Lemma 3, SN hierarchy | The Jansson–Nguyen–Sung pair digraph and the direct subset-closure checker. |
| Theorem 4, quintic positive dense level-two reconstruction | Manuscript proof with the journal's high-or-low rule and van Iersel's thesis on splitting maximal SN-sets. The constructor is exercised on exhaustive four-taxon inputs, planted type-2c networks and synthetic LEVEL2 tables. |
| Corollary 5, explicit simple fixed-level enumeration | Manuscript generalization of the SL-$k$ histories, including materialization and removal of duplicate networks. |
| Theorem 6, cubic probe lower bound | Manuscript argument using the published rigid network and coupling on one changed observation cell. |

The Lean graph model treats parent choices and reachability in a scaffold with fresh probe vertices. The constructor's word-operation bound, explicit enumeration bound and randomized lower bound are mathematical proofs in the manuscript.
