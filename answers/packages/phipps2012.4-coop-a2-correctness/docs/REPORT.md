# Lean coverage

| Claim | Lean declaration |
| --- | --- |
| The endpoint configuration enters A2’s connected, nonclique branch | `witness_branch` |
| The two displayed cuts are admissible, minimum, and obtained by the clockwise scan | `witness_admissible`, `witness_endpoint_order` |
| Distinct original taxa have positive target distance for positive weights | `witness_metric_positive` |
| The concrete cycle and chord give the A2 boundary and inner edge | `witness_boundary_and_inner` |
| The chord realizes the restricted partition metric and the displayed taxon pair has the stated target distance | `witness_projection` |
| The least weight of any walk in the concrete graph is the stated expression for arbitrary nonnegative real weights | `witness_distance` |
| The distance gap is strict for positive weights | `witness_strict_gap` |
| The strict gap survives any edge deletion, and endpoint replacement gives safe pruning | `witness_gap_after_deletion`, `replaceable_edges_preserve` |

The distance proof verifies a feasible vertex potential with gap parameter (t=min(w_a,w_b,w_d)). The potential bounds every walk from below, and one of the two boundary paths or the chord path attains the bound. The manuscript gives the geometric interpretation of the witness, the positive leaf-pendant form, the alternative minimum partition, the general min-plus formula, and the intact-gap sufficient condition.

The companion [face-minimality result](https://github.com/vltanh/phylogenetics-open-questions/tree/main/answers/packages/phipps2012.3-coop-a2-optimality) uses a different input whose A2 output realizes the metric. The Java release’s partition choices are untested.
