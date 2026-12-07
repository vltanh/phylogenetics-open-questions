# Lean scope

| Declaration | Manuscript claim |
| --- | --- |
| `corridor_iff` | Prefix and suffix placements at least and greatest endpoints can be combined at any intervening coordinate. |
| `last_residue_mode` | Last residue times determine the mode of the pair projection. |
| `ordinal_shape_mode` | Rank compaction preserves a pair's relative order. |
| `next_shape_pair_mode` | An ordinary move updates each pair mode, preserving it for a double gap. |
| `canonical_pair_mode` | The projected state preserves the mode using its canonical representative. |
| `pair_score_append` | Affine scoring through a concatenation carries the last projected mode. |
| `gapless_band_resets` | A nonempty gapless band resets every pair mode. |
| `layer_capacity` | The coordinate and rank count is bounded by total corridor width. |
| `pair_bound_consistent` | Pair Bellman inequalities sum to a consistent potential. |
| `pair_bound_admissible` | A consistent potential with terminal value zero bounds the path cost. |
| `pair_bound_dominates` | Restricting the feasible suffix family increases its least cost. |
| `reduced_edge_nonnegative` | Potential reweighting produces nonnegative edge costs. |

The manuscript gives the greedy extremum construction, complete
alignment-to-path correspondence, reachable-state counting bridge,
and the model-specific proofs of pair suffix projection and terminal
values. The indexed-heap complexity argument and the executable
search are manuscript and software scope.
