# Result status: Claimed

## Original scope

Catalogue ID: `collienne2021-discrete.1`.

> Can distances between caterpillar trees in DCTm be computed in time O(√n log n), as the paper achieves for caterpillar trees in RNNI?

The primary source is Collienne et al., *Discrete coalescent trees* (2021), Section 4.2, especially Theorem 3, Theorem 4, and Corollary 2. Its bound is **O(n√(log n))**. The catalogue misplaced the square root.

## Established result

The full distance for any two valid labelled caterpillars is the ranked-topology distance plus an explicit linear-time height formula. This includes arbitrary and disjoint cherries, arbitrary integer heights, and every admissible DCT_m ceiling. Combining the formula with the published inversion-counting backend achieves the authors’ requested O(n√(log n)) word-RAM bound.

The practical executable computes the entire distance in O(n log n) operations using a Fenwick tree; the theoretical faster inversion backend is cited and not claimed as implemented. A linear input-probe lower bound rules out the catalogue’s literal sublinear O(√n log n) reading for explicit raw trees.

## Remaining gap and disposition

The result covers the primary-source caterpillar question for every nontrivial labelled caterpillar. The pinned Lean package verifies the formula under the explicit unit-minimum and finite affine subdivision premises. The paper supplies the comparison with published FindPath+ and explains the interval subdivision argument.

Expanded-path output time, faster general-tree distances, and exact Euclidean time-tree geodesics are separate problems. The question is ready for external review; further throughput should go to a new untouched question rather than a smaller caterpillar subclass.
