# A matching leading-constant obstruction

For every integer `h ≥ 0`, take four fixed labelled complete rooted binary
trees `B0, B1, B2, B3` of height `h`, with every edge of length one.  Give the
leaves of `Bi` labels `(i,w)`, where `w` is a binary word of length `h`.
Choose one of the three quartets on the four blob indices.  Use two new
degree-three vertices joined by a unit central edge, and join each blob root
to its prescribed quartet vertex by a unit arm.  For `h=0` a blob root is
itself a labelled leaf.  For `h>0` its two child edges and its arm give degree
three.  Every other internal vertex also has degree three.  The graph is a
tree, all its edges have length one, and it has `n = 4 · 2^h` labelled leaves.

## Exact distances and edge-depth

Distances within one blob are independent of the central quartet.  A pair of
leaves in distinct blobs has distance `2h+2` if the two arms meet the same
quartet vertex, and `2h+3` otherwise.

The following table computes the nearest leaf beyond every possible directed
edge, measuring from the tail of that edge, exactly as in King--Zhang--Zhou's
definition of edge-depth.  A blob vertex has depth `k` if its distance from
the blob root is `k`.

| Directed edge | Nearest leaf distance | Reason |
| --- | ---: | --- |
| Central edge, either direction | `h+2` | Cross the central edge and one arm, then descend `h` levels. |
| Quartet vertex to a blob root | `h+1` | Cross the arm and descend the blob. |
| Blob root to its quartet vertex | `h+2` | Cross its arm, take the other arm on that side, and descend. |
| Blob parent at depth `k` to a child, `0 ≤ k < h` | `h-k` | Continue down that child subtree. |
| Blob child to its parent at depth `k` | `h-k+1` | Go up one edge, then down the sibling subtree. Every leaf outside that sibling subtree is farther. |

Thus the actual edge-depth is `g=h+2`; the maximum is attained at the central
edge, and every other entry is at most `h+2`.

## Indistinguishability and its exact scope

For any cutoff `τ < 2h+2 = 2g-2`, every cross-blob answer is undefined.  The
within-blob answers are the same in all three trees.  Therefore the complete
bounded-oracle tables agree, despite the three distinct labelled topologies.
This excludes every exact reconstruction method, regardless of its number of
queries.  It also excludes probability-one reconstruction by a randomized
method: the same observable input has three different required outputs.

For each fixed `0<c<2`, choose `h` sufficiently large that
`(2-c)h > 2c-2`.  Then `τ=cg=c(h+2) < 2h+2`, while `τ` tends to infinity
as `h` increases and the maximum edge length remains one.  Hence a universal
threshold with coefficient below two is impossible even in the asymptotic
regime where the upper bound is subquadratic.  Together with the `2+ε`
upper bound, this determines the optimal leading coefficient.  It does not
prove impossibility at `τ=2g`, or close the additive gap of two.

## Formal and computational coverage

`lean/BoundedReconstruction/LowerBound.lean` defines the leaf addresses,
within-blob distances recursively, central quartet path distances, and the
literal truncated oracle.  Its complete proof terms establish all-height
oracle equality, distinct path-distance matrices, the impossibility of a
common recovery function, the leaf count, and the arbitrary-coefficient
threshold.  It contains no assumed oracle-equality or reconstruction-failure
premise.  No Lean compilation has been performed.

The elementary graph realization and the directed-depth table above are
proved in prose.  This module does not formalize their identification with a
general graph path-distance or edge-depth API.  The precise formal target is
the explicit recursive path-distance model, not a claim that a general graph
library has certified every graph property.

The independent Python checker constructs the actual adjacency-list trees
at heights zero through five, checks every leaf distance against the stated
formula, recomputes edge-depth from every directed edge, and compares all
three truncated tables.  These finite checks validate the implementation
and are separate from the arbitrary-height mathematical proof.

## Provenance

King, Zhang and Zhou, *On the Complexity of Distance-based Evolutionary Tree
Reconstruction* (SODA 2003), Section 2, defines the exact bounded oracle and
edge-depth.  Their Section 4 proves query-complexity lower bounds
`Ω(n κ(2τ,1/8))` and `Ω(n²/τ)`.  Their Theorem 5.1 gives quadratic
reconstruction at `τ≥2g`, while their subquadratic theorem uses a threshold
above `4g`.

- [Original SODA paper](https://csaws.cs.technion.ac.il/~moran/COURSES/papers/king%26ZZ-soda03.pdf)
- [Complete technical report, HPL-2002-267](https://shiftleft.com/mirrors/www.hpl.hp.com/techreports/2002/HPL-2002-267.pdf)

Inspection of those lower-bound sections did not locate this exact
quartet-blob threshold statement.  The construction is an elementary
indistinguishability argument, presented as a matching obstruction for the
new upper bound; no claim of priority for this simple lower bound is made.
