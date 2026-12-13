# Lean and Palomar draft

The project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` in the toolchain and lockfiles. Definitions encode the labelled core obtained after removing leaves, the long port paths, the remaining forest, the eligibility rules, and the separate positively weighted network model.

The scaffold targets the eligible-distance lemma, uniqueness in Theorem 1, and the counterexample family in Theorem 4. The labelled core distances in the first two targets are two less than the network leaf distances for distinct labels. Both theorem files list three unfinished proofs. The complexity and low-level published classification are stated in the manuscript. Lean, Comparator and NanoDa compilation are deferred.
