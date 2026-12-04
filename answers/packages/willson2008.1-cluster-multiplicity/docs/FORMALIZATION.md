# Formalization status

The pinned Lean draft uses directed reachability on an explicit finite arc set, an injective map from base labels to graph vertices, and Willson's one-site constraints. It formalizes the six targets listed below. All six proof bodies are unfinished. Challenge and Solution use identical definitions and target types. The polynomial running-time analysis and large example are in the paper and checker.

| Paper | Target | Proof work |
| --- | --- | --- |
| Lemma 1 | `site_origin` | Propagation along two normal witnesses gives the greatest common ancestor, using the normal and shortcut-free hypotheses. |
| Lemma 1 | `ancestral_state` | The origin test excludes downstream origins, leaving ordinary propagation along the fixed normal path. |
| Theorem 2 | `recover_clusters` | Apply both support multiplicity inequalities. |
| Theorem 2 | `recover_arcs_labels` | Prove regularity of the descendant cluster map and recover covers and sample labels. |
| Theorem 2 | `recognition_iff` | Transport sites through the recovered cluster diagram and prove that candidate labels and states realize the observations. |
| Theorem 3 | `strict_threshold_sharp` | Instantiate the two six-vertex graphs and construct the repeated site panel. |

The project pins Lean, mathlib and all transitive dependencies. Lean elaboration, proof checking and Comparator execution are deferred.
