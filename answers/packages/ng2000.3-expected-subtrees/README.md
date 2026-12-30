# High-confidence expected rooted subtrees

For every fixed rational confidence `0 < c < 1`, exact lift feasibility is NP-complete. Even if one tree displays all requests, matching their probabilities can encode a graph coloring. For a fixed rational `c ≤ a < 1` the construction uses just `a` and `(1+2a)/3`. A guard gives the same probability to a rooted triple and its extension by an external leaf. Equality forces both display events to agree on every positive-weight tree.

The [paper](docs/paper.pdf) gives the reductions and the complexity argument. The [formal scope](docs/FORMALIZATION.md) identifies the checked declarations and the deductions on paper. See [verification](VERIFICATION.md) for the literal pruning tests, the axiom audit and the independent kernel checks.
