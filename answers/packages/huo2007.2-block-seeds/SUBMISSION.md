# Source package and verification

The standalone archive includes this note, the TeX and PDF, the Python solver and verifier, the Lean project, and Palomar metadata. The project pins Lean `v4.37.0-rc1` and Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The manifest and lockfile include the remaining Lean dependency revisions. Python uses the standard library.

Regenerate or check the archive from the package directory.

```sh
python checks/package.py
python checks/package.py --check
```

The challenge and solution modules contain 13 identical unfinished proof targets, namely `glue_single`, `glue_forest`, `crossing_count`, `route_certificate`, `routed_minimum`, `shortcut_leg`, `best_path_partition`, `noninteracting_constant`, `interaction_optimum`, `witness_optimum`, `witness_bag_seed`, `witness_star_bound` and `retains_seed_pool`. Lean elaboration, kernel verification, and Comparator compilation are deferred. The manuscript uses a metric, which the Lean model specializes to rational-valued costs. In the statements, the graph algorithms provide bag order and routes. The graph-to-order, connected-bag contraction and runtime arguments are in the manuscript, with contraction's triangle step stated as `shortcut_leg`. The annealing target assumes validity of the visited alignments. The manuscript proves validity and connectivity from the prescribed gap swaps.

The independent Python checks enumerate all small alignments for 70 interaction-graph inputs, verify four routed minima and 48 route legs in the four cases, and compare 48 admissible partitions across nine guide-order cases. They also verify the strict seven-row examples for run lengths 6 and 8 and check word preservation and incumbent cost on completed runs. These are synthetic exact-cost checks.
