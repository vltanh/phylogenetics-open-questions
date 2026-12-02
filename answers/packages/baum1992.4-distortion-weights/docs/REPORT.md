# Statement audit

| Manuscript | Compared statements | Representation |
| --- | --- | --- |
| Lemma 1 | remove_free_leaf, suppress_free_vertex | A reversible edge contributes one when its endpoint states differ. The two finite minima are the alternatives for an unobserved Bool state. |
| Lemma 2 | step_bounds, normalized_loss | A finite connected edge table has observed states only at vertices of degree one. HasMinimum defines achieved optimality across all consistent extensions. The bounds need no acyclicity, so the graph formulation includes every tree. |
| After Lemma 2 | weight_bounds | Finite comparison indices and real losses in the unit interval. Division by zero on the empty sum gives the paper's zero-distortion averaging convention. |
| Theorem 3 | excess_bound | The candidate predicate and both optimum hypotheses share one domain. Observed column excesses are nonnegative. The final equivalence gives the stated agreement of optimal sets whenever zero excess occurs. |

The two pruning statements formalize the local operations of the paper. Applying them successively reduces the score to the observed subtree. The constructions attaining the extremal step counts and the two-state scoring recurrence are described in the paper and checked on examples in Python. The implementation uses the same overlap threshold, inclusive of any designated outgroup leaf, and preserves original columns after restriction.

Definitions and all six signatures were compared across the library, Challenge and Solution. Draft proofs are present for both pruning rules and the normalized loss inequality. Three library proof holes remain for the graph step bound, the mean weight bound and the minimizer bound. Lean elaboration, kernel verification, Comparator and Palomar preflight were deferred.
