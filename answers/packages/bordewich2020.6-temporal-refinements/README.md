# Temporal networks on multifurcating trees

The [manuscript](docs/paper.pdf) gives a constructive fixed-parameter
algorithm for rooted input trees on a common leaf set. The parameters are
the excess-indegree rank, maximum input outdegree, and maximum number of
multifurcations on a root-to-leaf path. It handles both binary and
multi-parent temporal tree-child output and bounds the size of a negative
subprofile when refinement lists are bounded. The question with rank and
degree alone remains open here.

The [reference solver](algorithm/temporal.py) represents each input tree
by its family of proper nonsingleton clusters. Call `search(taxa, profile,
k, binary)` with frozen sets. It returns a root, vertex times, and arcs
when it finds a network of rank at most `k`. It uses an exhaustive
cherry-picking subroutine for the binary-input oracle.

Run `lake build` in `lean/`. The thirteen verified [targets](lean/palomar/TemporalRefinement/comparator.json)
cover the depth bound, the literal switching count, the negative-subprofile
certificate under its list hypotheses, and the star-family donor counts.
The manuscript proves the reductions and constructive runtime.

The [standalone archive](submission.zip) contains the manuscript, solver,
and Lean package. Verify it with `sha256sum -c submission.sha256`.
