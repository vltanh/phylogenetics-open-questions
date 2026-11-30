# Claim status and limits

**Catalogue status requested: Claimed.** This means that the draft supplies the requested reverse construction in the complete linear coefficient framework, with its exact reconstruction and positivity limits. It does not mean publication, external acceptance, or machine verification.

## Established in the draft

1. Every complete linear split index supplies a complete supported cluster index by normalizing each nonzero-mass side and choosing a uniform row on a zero-mass side. Nonnegative input coefficients give a descendant index.
2. Scalar reconstruction is possible exactly when a zero-mass side has zero restriction. The side mass is forced, nonzero-mass rows are unique, and zero-mass rows have the full supported-complete fiber.
3. The fixed half-lift has exactly the rows with side masses $1/2$ as its image. Its local inverse is uniquely $2g$.
4. A signed affine correction always gives supported complete rows. Retaining the side mass permits exact recovery of the original restriction.
5. No affine map from the probability simplex to itself can extend the exact half-inverse when the selected side contains two taxa and the other side is nonempty. Midpoint preservation only for point-mass pairs already forces the contradiction.
6. Fair Proportion and Shapley reverse to cluster Fair Proportion. Every generalized Pauplin right-inverse row has side mass $1/2$, so the exact half-inverse applies even to signed coefficients.

## Choices and boundaries

- A zero-mass side with zero restriction does not determine a unique reverse row. Uniform allocation chooses one member of its fiber.
- A signed side can have mass zero without having zero restriction. The exact scalar reconstruction is then impossible; the draft characterizes this obstruction rather than claiming it disappears.
- A full cluster $X$ has no proper associated split. Its uniform row is an explicit completion convention.
- The resulting diversity index is linear in cluster weights. The normalized reverse operation is generally nonlinear in the input coefficients. The signed affine correction need not preserve nonnegativity.
- No universal inverse is claimed for arbitrary nonlinear diversity indices, arbitrary additional axioms, or all conceivable cluster/split transformations. Those are outside the stated construction problem addressed here.
- Conditioning, forward lifts, and the known Fair Proportion–Shapley relationship are credited. No general priority claim is made for the elementary algebra.

## Verification status

The Lean files have been read against the mathematical arguments, including an independent agent review. They are **uncompiled**. No elaboration, kernel check, executed axiom audit, Palomar Comparator run, NanoDa check, or external submission is claimed. The source-review record is [checks/SOURCE_REVIEW.md](checks/SOURCE_REVIEW.md). The exact Python checks are supplementary finite evidence and do not replace the general proofs.

There is no remaining mathematical gap claimed within the explicit construction and characterization above. Independent peer review and Lean elaboration remain outstanding validation steps. Further naturality, continuity, ranking, and application questions would be additional research tasks, not results established by this draft.
