# Pattern limits in a finite hidden-rate alignment model

**Question** [waddell1997-hadamard.4](../../../questions/waddell1997-hadamard.4.json)

[The manuscript](docs/paper.pdf) gives a criterion for a prescribed frequency limit under dependence along the alignment. The empirical pattern vector converges almost surely to the stationary emission law of the reachable closed hidden class that is eventually entered. The desired limit holds exactly when every such class gives the same target vector. The proof uses the finite-state Markov chain ergodic theorem on hidden and observed pairs, allowing periodic classes.

The decision script computes the class laws from rational transition, initial and emission probabilities. The example preserves every one-site marginal of a two-rate symmetric binary model, but the zero-refresh chain keeps a single rate along the entire alignment. The inverse estimate then converges to one of two wrong path lengths. For positive refresh the same inverse is consistent. The note explains which phylogenetic guarantees transfer from the marginal and identifies the limits under within-tree switching and misspecification.

## Checks

Run these commands from the package root.

~~~sh
python checks/class_patterns.py checks/example.json
python checks/verify.py
python checks/review.py
~~~

The checks cover rational closed-class calculations, periodic and transient paths, stationary lag moments and the two-tip inverse. The [Lean proofs](lean/PatternLimits/Main.lean) cover the conditional prescribed-limit criterion, the finite refresh calculations and the binary inverse. The unconditional entry, stationary existence, path-space ergodic and expectation claims are proved in the manuscript. The finite refresh moments use its matrix and emission formula, and the connection to the path-space cylinder law is a manuscript result. The manuscript also supplies the binary frequency limits and class probabilities and the phylogenetic estimator applications. The [standalone Comparator archive](submission.zip) includes the manuscript, checks and pinned Lean source.
