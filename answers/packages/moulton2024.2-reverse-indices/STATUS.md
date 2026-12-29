# Claim status and limits

The Lean package verifies the reverse construction in the complete linear coefficient framework, including exact reconstruction and positivity limits.

## Verified results

1. Every complete linear split index supplies a complete supported cluster index by normalizing each nonzero-mass side and choosing a uniform row on a zero-mass side. Nonnegative input coefficients give a descendant index.
2. Scalar reconstruction is possible exactly when a zero-mass side has zero restriction. The side mass is forced, nonzero-mass rows are unique, and zero-mass rows have the full supported-complete fiber.
3. The fixed half-lift has exactly the rows with side masses $1/2$ as its image. Its local inverse is uniquely $2g$.
4. A signed affine correction always gives supported complete rows. Retaining the side mass permits exact recovery of the original restriction.
5. No affine map from the probability simplex to itself can extend the exact half-inverse when the selected side contains two taxa and the other side is nonempty. Midpoint preservation only for point-mass pairs already forces the contradiction.
6. Fair Proportion and Shapley reverse to cluster Fair Proportion. Given a right inverse of the cut matrix, the corresponding generalized Pauplin row has side mass $1/2$. The exact half-inverse applies even to signed coefficients.

## Choices and boundaries

- A zero-mass side with zero restriction does not determine a unique reverse row. Uniform allocation chooses one member of its fiber.
- A signed side can have mass zero without having zero restriction. The exact scalar reconstruction is then impossible; the draft characterizes this obstruction rather than claiming it disappears.
- A full cluster $X$ has no proper associated split. Its uniform row is an explicit completion convention.
- The resulting diversity index is linear in cluster weights. The normalized reverse operation is generally nonlinear in the input coefficients. The signed affine correction need not preserve nonnegativity.
- No universal inverse is claimed for arbitrary nonlinear diversity indices, arbitrary additional axioms, or all conceivable cluster/split transformations. Those are outside the stated construction problem addressed here.
- Conditioning, forward lifts, and the known Fair Proportion–Shapley relationship are credited. No general priority claim is made for the elementary algebra.

## Verification status

The pinned build and axiom audit passed for all 58 targets. Comparator passed using Lean’s default kernel. NanoDa was unavailable locally. The mathematical review and exact Python checks are recorded in [checks/SOURCE_REVIEW.md](checks/SOURCE_REVIEW.md).
