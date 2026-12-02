# Pattern limits in a finite hidden-rate alignment model

**Question** [waddell1997-hadamard.4](../../../questions/waddell1997-hadamard.4.json)

[The manuscript](docs/paper.pdf) gives a criterion for a prescribed frequency limit under dependence along the alignment. The empirical pattern vector converges almost surely to the stationary emission law of the reachable closed hidden class that is eventually entered. The desired limit holds exactly when every such class gives the same target vector. The proof uses the finite-state Markov chain ergodic theorem on hidden and observed pairs, allowing periodic classes.

The decision script computes the class laws from rational transition, initial and emission probabilities. The example preserves every one-site marginal of a two-rate symmetric binary model, but the zero-refresh chain keeps a single rate along the entire alignment. The inverse estimate then converges to one of two wrong path lengths. For positive refresh the same inverse is consistent. The note explains which phylogenetic guarantees transfer from the marginal and identifies the limits under within-tree switching and misspecification.

## Checks

Run these commands from the package root.

~~~sh
python checks/class_patterns.py checks/example.json
python checks/verify.py
~~~

The checks cover 3,125 exact two-state class calculations, 3,750 exact lag moments, a periodic/transient example and the explicit two-tip inverse. The [draft Lean source](lean/PatternLimits/Main.lean) has eight unfinished proof bodies. It uses finite-dimensional distributions to specify the model, and states Theorem 1 and Propositions 2–3. The binary example formalizes the mismatch marginal using a Boolean observation alphabet. The draft extends the distance inverse by zero outside its range. The empirical mismatch is eventually in the natural range almost surely, as shown in Proposition 3. The prose discussion of generic phylogenetic optimizers gives applications of these results. The [standalone Palomar source archive](submission.zip) includes the manuscript, checks and pinned Lean project. Lean and Comparator compilation are deferred.
