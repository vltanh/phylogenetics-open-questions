# Lean draft

The standalone project pins Lean v4.37.0-rc1 and Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Its manifest pins the full resolved dependency graph.

| Declaration in `MultiCopyMetricChallenge` | Manuscript statement |
| --- | --- |
| `distinct_witness_mass` | Theorem 1, correction for coinciding witness species after removing the two focal species |
| `distinct_outside_arm_mass` | Theorem 2, mass of the other two copies in distinct arms outside a given arm |
| `weighted_two_branchpoint_identity` | Theorems 1–2, probability weighting of the two-branchpoint counts |
| `half_edges_sum_to_local_separation` | Proposition 4, sum of the two path half-edges equals the local separation expression |

The finite-world identity takes the two-branchpoint incidence law as an explicit assumption. The graph derivation of that incidence, centroid search, MSC and DLCoal probability arguments, concentration, and arithmetic cost remain at manuscript level. Each target contains one unfinished proof in the Challenge and one in the draft Solution. Neither Lean nor Comparator has been run.
