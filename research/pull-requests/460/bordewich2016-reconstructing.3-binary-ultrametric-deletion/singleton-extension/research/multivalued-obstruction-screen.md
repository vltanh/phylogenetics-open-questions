# Sound obstruction screening for multivalued exact distance sets

**Status: partial necessary condition for the original 2016 set-valued problem.
This does not decide network realizability.** The singleton problem is
completely characterized in the accompanying paper; the multivalued case is not.

## A necessary strict selector

For any positive-tree-arc binary ultrametric tree-child network N with exact
sets D[x,y] of **all** simple up-down path lengths, select one incoming arc
at each reticulation. Suppress unary vertices, obtaining a positive binary
equidistant support tree T (the proof is in the singleton paper).
For every pair x,y its unique path length d_T[x,y] is a member of D[x,y].
For every distinct a,b,c the three selected values have exactly one
strictly smaller value and two equal larger values.

Therefore, for each taxon triple (a,b,c), a necessary condition is the
existence of values

    x in D[a,b], y in D[a,c], z in D[b,c]

such that (x<y=z) or (y<x=z) or (z<x=y). Call the triple **locally
infeasible** when no such choice exists.

If a deletion set K gives an exact tree-child realization of the
restricted set-valued data, then K intersects every locally infeasible
triple. This is a rigorous hypergraph hitting-set lower bound on the
*full multivalued original problem*, not just on singleton inputs.

## Efficient preprocessing and limitations

To test one triple, for each choice of the small pair intersect the other
two sets and test if the intersection contains any value greater than
the minimum of the small-pair set. This is exact: the minimum is the
most favorable possible small value, and the maximum of the intersection
is the most favorable common large value. Three intersections suffice.
With each pair set stored as a sorted list of at most m numbers, the
obstruction hypergraph can be constructed in O(n^3 m) two-pointer
comparison operations (plus input sorting). Naive finite-set
intersection is also sound.

Greedily pick disjoint locally infeasible triples. If the packing has p
triples, every exactly realizable subset requires at least p deletions.
This supplies an inexpensive lower-bound and rejection certificate for
a budget k<p; it does **not** produce a feasible network.

The condition is **not asserted sufficient** when input pairs contain
multiple lengths. A compatible positive binary support tree picks only
one length per pair, but exact network realization must produce every
prescribed length and no others. The singleton iff theorem is the
special case in which these obligations coincide.

## Research provenance and checks

The positive binary support-tree argument is recorded in
docs/paper.tex. The generic hitting-set obstruction method has close
prior art in Sidiropoulos, Dingkang Wang and Yusu Wang (SODA 2017),
DOI:10.1137/1.9781611974782.43. The original exact set-valued network
problem is Bordewich--Tokac (2016), DOI:10.1016/j.dam.2016.05.011.

This is a sound but elementary consequence, not claimed to settle the
multivalued question or to be the first local obstruction of its kind.
Its all-order proof is mathematical; this multivalued extension has
**no new Lean theorem declaration**. The existing finite singleton
hitting-set Lean source remains uncompiled.

The independent Python checker tested 3,375 nonempty set-valued triples
exhaustively over subsets of {1,2,3,4}, 64 singleton triples,
1,100 planted positive binary matrices with extra allowed lengths,
and 1,100 random matrices with valid disjoint-packing certificates.
All passed; finite checks are not a proof of the all-order claim.
