# Formalization scope

The draft uses gap-free binary alignments, normalized Hamming distance and the historical initializer's rank cutoff including the self entry. Seed lists save nonself candidates. The mathematical coverage condition is automatic for these gap-free inputs and the identical-row exception is inapplicable to the distinct rows in the theorems.

| Paper claim | Lean targets |
| --- | --- |
| Proposition 1, full-scan characterization and site-call count | `ordered_cover`, `scan_bounds` |
| Proposition 2, optimal coverage on groups | `balanced_groups` |
| Theorem 3, equidistant family | `walsh_all_scan` |
| Theorem 4, distance band and short-width existence | `distance_band`, `short_all_scan` |
| Theorem 5, accepted transfer with zero recall | `zero_recall` |

The C release and finite checks are separate executable evidence. The theorem statements model the historical single-level rule. The 2.2.0 replay focuses on examples for which the minor difference in candidate handling leaves their conclusions unchanged. The source bridge, asymptotic arithmetic, and relation between logarithmic multipliers and the short-width bound are given in the paper.

All seven proofs in the library, Challenge and Solution are unfinished. Lean compilation and Comparator were deferred.
