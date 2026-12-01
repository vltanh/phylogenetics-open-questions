## Partial: sparse higher-order lassos and minimum binary separations

Addresses **huber2013.2**, the 2013 question about lassoing and corralling rooted
equidistant trees from incomplete k-dissimilarities.

The directory gives a complete fixed-topology characterization for sparse
three-taxon subtree observations. A resolved triple has value `h(u)+2h(v)` and an
unresolved triple has value `3h(v)`. The resulting gain graph is a lasso exactly
when every component has an unbalanced cycle. This yields the unrestricted affine ambiguity
space, exact recognition/reconstruction, minimal bases, and implemented
minimum-cost measurement selection through standard matroid greedy.

It also proves a uniform limitation of the original pairwise theory: for
`k=3, n≥5`, and for `k≥4, n≥2k+3`, a binary tree can have a minimum-size `n−1`
equidistant k-lasso that fails even to corral its topology. The construction uses
literal positive five-leaf trees and an arbitrary-anchor padding identity.

### Prior work and scope

- A full refresh inspected 375 PRs, 408 branches, the main tree, question IDs and
  semantic overlap, followed by a current check of all 456 PRs and 488 branches. No prior approach to
  `huber2013.2` or this higher-order sparse criterion was found. PR #109 concerns
  the distinct pairwise root-degree question `huber2013.1`; earlier triplet-cover
  PRs concern pairwise observations.
- **Known in literature:** Pachter–Speyer already proves full-table reconstruction
  for `n≥2k−1`; it is an explicit calibration input, not a new claim. Rubei and
  Herrmann et al. study complete-table recognition. Dress–Huber–Steel develops
  the pairwise lasso matroid. Zaslavsky's gain-graph/frame-matroid rank and basis
  theory and Edmonds's greedy theorem are classical and explicitly credited.
- The claimed contribution is the sparse rooted-triple application, its exact
  constructive consequences and anchor specialization, and minimum-cardinality
  binary separation at every higher order.
- **Partial:** general topological/weak higher-order lassos and unrestricted
  equidistant k-lassos for k≥4 remain open here.
- **Boundary qualification:** dimension statements concern the linear kernel and
  unrestricted affine fibers. A particular feasible fiber can collapse at zero
  pendant lengths; strictly positive edge lengths ensure the same local feasible
  dimension. An exact five-leaf example is included and checked.

### Deliverables and verification

One question directory contains a draft paper/PDF, pinned Lean/Mathlib source,
independent Challenge/Solution with matching definitions and eight targets,
Comparator configuration and metadata, a deterministic Palomar source archive,
repository/literature records, and exact-rational algorithms/checks.

The Lean draft is **source reviewed, uncompiled**. It proves the complete forest
kernel/affine-fiber theorem, literal finite binary hierarchies and edge-cut
counterexamples, and arbitrary-anchor cut transport with explicit calibration
injectivity. General forest existence, the all-tree LCA/height bridge, height-cone
perturbation, cycle/basis consequences, and the published calibration/basis
extraction remain paper-level boundaries stated identically throughout. There
are no new axioms or proof holes in the library/Solution; the Challenge has eight
intentional holes. No kernel verification or external Palomar submission is
claimed.

Exact checks passed for 108,086 sparse families, 1,163 independent edge-cut triple
identities, small minimum-cost bases, triple counterexamples on 5–15 leaves, and
minimum-size padded counterexamples at k=4–8. PDF and source/archive QA are
recorded in the directory.
