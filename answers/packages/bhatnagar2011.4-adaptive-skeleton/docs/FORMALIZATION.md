# Lean coverage

The canonical declarations are in [AdaptiveSurvey.Main](../lean/AdaptiveSurvey/Main.lean). Their statements cover the local barycentric simplex, exact quadratic slack including the zero-radius case, convex monotonicity under refinement, exact capped pruning options, the quadratic occupied-cell estimate, the Monge inequality for finite weighted binary chord costs, and the absolute-loss breakpoint example.

The pruning theorem characterizes all attainable slot-cost pairs of a bounded-depth hierarchy. The minimizing array and backpointer implementation, operation bounds, global binary candidate reductions, covering estimates, lattice comparisons and the recursive update are mathematical and executable results in the manuscript package.

Run `lake build` and `lake env lean scripts/Audit.lean` from the Lean project. The proved targets use `propext`, `Quot.sound` and `Classical.choice`. The Challenge module supplies statements for Comparator, and the Solution imports the canonical proofs.
