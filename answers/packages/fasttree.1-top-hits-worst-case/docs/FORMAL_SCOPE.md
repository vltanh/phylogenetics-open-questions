# Formal scope

| Manuscript argument | Lean declaration |
| --- | --- |
| Proposition 1, complete coverage, seed count bounds and exact distance evaluation count | `TopHits.scan_bounds` |
| Theorem 4, a sufficiently narrow distance band excludes transfers | `TopHits.distance_band` |
| Theorems 3 and 4, an initializer without transfers scans every leaf | `TopHits.no_transfer_scans` |
| Theorem 5, rescoring cannot recover a true hit absent from the prefix | `TopHits.transfer_omits` |
| Theorem 3, distinct Walsh rows differ in half the columns and force the quadratic scan | `TopHits.walsh_equivalent_distances`, `TopHits.walsh_all_scan` |

The finite scan uses the assigned set, the ordered full seeds and a per-step evaluation count. Walsh row and column indices are identified with binary vectors, and a one-coordinate translation pairs matching and mismatching columns. The distance-band lemma operates on the historical cutoff model, including its self entry.

The manuscript proves the characterization by ordered coverage, grouped examples, short-alignment existence by the Hoeffding bound, and the explicit zero-recall family. Source inspection and native replays establish the connection between the mathematical gate and historical executable behavior.
