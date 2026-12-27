# Exact weighted rearrangement scoring with a minimum moved length

This package addresses the ITT scoring part of `cosner2000-heuristic.4`. It uses signed orders with distinct markers and the printed minimum moved interval of two markers. The bounded-score algorithm preserves all three move types and positive weights on linear and circular orders. The circular result gives exact scoring parameterized by the number of differing adjacencies when weight ratios are fixed.

The manuscript, source audit, reference code, synthetic checks and pinned standalone source bundle are included. `src/score.py` accepts positive integral costs or exact rational costs using Python's `Fraction`. The Python reference evaluates bounded scores. The circular bound in the manuscript specifies how to choose a complete search budget, or to search the finite permutation graph when every shared strip is a singleton.

Run the checks from this directory with `python -B checks/verify.py`. The three Lean statements are drafts with unfinished proofs. Lean compilation and Comparator execution are deferred.
