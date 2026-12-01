## Status: Partial; scoped theorem: Claimed

Question `chockalingam2020.1` asks for an indel-aware extension of the bidirectional ACS heuristic. Unequal matched lengths make its mismatch-only aggregation insufficient. This PR supplies a practical bounded-edit extension and an exact, sharp description of the intervals represented by a selected anchor family.

For each exact anchor and budget `k`, the `k+1` left/right budget splits produce feasible source intervals whose subintervals are precisely the closure of all anchored feasible alignments. Literal edit-transcript cuts handle unequal target lengths. The `k+1` bound is necessary for every `k`, even against arbitrary feasible interval representations. A prefix-maximum sweep combines anchors and dominates the same-anchor mismatch baseline.

The directory contains the draft paper, Python implementation, complete source-reviewed Lean proof draft, independent 20-target Palomar Challenge/Solution, pinned Lean/Mathlib project, schema-v0.4 metadata, reproducible checks and deterministic submission archive. It follows the Fischer reference layout. This PR changes only this question directory.

Validation: 91,260 exhaustive anchor/budget profile comparisons, 317,080 profile entries, 14,384 frontier states, 3,844 complete heuristic profiles, 13 tight families and five asymmetric boundary cases pass against independent oracles. Six synthetic-indel benchmarks are recorded without a tree-accuracy claim. Shared definitions and target statement headers are checked exactly.

The classical Landau–Vishkin extension engine and earlier exact edit-ACS algorithms are explicitly credited. The ideal-index bound is `O(n+A(k+1)^2)`; the supplied comparison-based Python index gives `O(n log^2 n+A(k+1)^2)` time. The Python engine and suffix-array index are not formally refined to Lean.

Lean compilation, kernel verification, Comparator and NanoDa were not run. The result remains partial for the original phylogenetic-performance question: no improved tree accuracy, distance calibration, sparse-anchor approximation ratio or global exact edit-ACS completeness is claimed. No external submission or acceptance is claimed.
