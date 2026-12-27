# Lean draft

The Lean and Comparator sources have been left uncompiled. The toolchain and transitive dependencies are pinned in `lean/`. The standalone deterministic archive includes the paper, code, sources and Palomar v0.4 metadata.

- `admissible_iff_screen` states the root-edge equivalence of Theorem 1. The definitions use simple binary cactus graphs, explicit arc orientation/root subdivision, and integer ages. The proof gives integer ages even though the model permits real ages. The code's Euler-interval implementation and time and space bounds are manuscript-level.
- `physical_hybrid_zero` states the per-candidate physical zero invariant in Theorem 2. Reapplying it to every topology is the search invariant. This is the only Solution declaration with a drafted tactic proof.
- `physical_grid_counts` states the two cardinalities in Theorem 2 for independent coordinate choices.
- `grid_error` states the minimum and error guarantee of Theorem 2, conditional on the explicit CF certificate interface. That interface contains the probability floor and perturbation bound proved in the manuscript by NMSC coupling, with the biological probability-kernel construction and coupling left manuscript-level. Topology admissibility and edge counts are upstream conditions in this target.

Three Solution proofs remain unfinished. Challenge intentionally leaves all four statements open. The source adds no axiom declarations.
