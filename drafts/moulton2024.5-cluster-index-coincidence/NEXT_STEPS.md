# Remaining scope and next research target

The current paper settles the local universal-weight criterion for arbitrary
cluster systems, and the fixed-weight formula and positive-feasibility graph
criterion for all systems of rank at most three. The positive-feasibility theorem
also covers unrestricted-rank systems whose nonzero coefficient discrepancies
have one positive coordinate, or one negative coordinate after a common sign
reversal. No assertion of closure for the entire catalogue question is made.

## Candidate unbounded-rank family

The next targeted extension is a complete description of all coincidence
weights for cluster systems built from a triangle-free graph of minimum degree
at least two. Include all singleton clusters, all edge pairs, and every closed
neighborhood `N[v]`. The intended proof has three steps:

1. Distinct closed neighborhoods form an antichain. The maximal children of
   `N[v]` are precisely its incident edge pairs.
2. If `d_v` is the graph degree, its discrepancy should be
   `(d_v-1)/(2(d_v+1))` times the vector that is one at `v` and `-1/d_v`
   at each neighbor.
3. Weighted coincidence should then be equivalent to
   `w(N[v]) (d_v-1)/(2 d_v (d_v+1))` being constant on each connected component,
   by the finite harmonic maximum principle. Singleton and edge weights would
   be arbitrary positive numbers.

This candidate is recorded for the next pass. The general graph construction and
maximum-principle correspondence have not been included as claimed paper results
or as Lean targets. A full proof and source-faithful Lean bridge remain to be
written and independently reviewed before adding the theorem.

The six-taxon `K2,4` instance in `checks/larger_cancellation.json` is supplementary
finite evidence. It has clusters of size five, belongs to the one-source class,
and its displayed positive weights give equal scores by exact execution. It
demonstrates that the generic class is wider than rank three; it is not evidence
that the unfinished general-family theorem is formally verified.

## Broader unresolved cases

For higher-rank systems, a discrepancy may have several positive and several
negative coordinates. The current directed-flow argument then loses its single
source interpretation. Merely writing a coefficient-kernel equation or running
an unrestricted linear program would not provide the structural characterization
sought here. Useful next directions are a source-faithful residual-propagation
formula on the cluster DAG, structural classes admitting a common sign
potential, and split-index counterparts of the fixed-weight result.
