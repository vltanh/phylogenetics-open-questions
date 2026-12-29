# Mathematical and source review

Reviewed 1 December 2026 against the original PR #112 head
`937ffc1207122659705dc34e36a14b3ef1772e53`, the manuscript, and the full
published text of [Karcher, Zhang and Matsen (2024)](https://link.springer.com/article/10.1007/s11538-024-01338-5).

The original catalogue question asks for Bayesian construction of large trees
from smaller overlapping analyses. The 2024 paper supplies an implemented
variational method for precisely those inputs and outputs. Section 2.1 defines
rooted bifurcating topology distributions, literal taxon restriction, and the
forward loss `sum KL(input_i || restricted_output_i)`. It also explicitly gives
the positive-weight version before specializing its algorithms to equal weights.
Our weights sum to one; dividing arbitrary positive weights by their total
rescales that loss without changing its optimizers. The original question's
verified literature status therefore remains **Solved**.

This package's distinct contribution is a complete exact optimization result
for a stated cover class. Every local taxon set consists of the same nonempty
core and a disjoint private petal. The number of analyses and all taxon counts
are unrestricted. Any two overlapping analyses meet this cover condition.
The forward orientation matches the published objective; the output class
contains all binary-tree distributions, while the published optimization uses
tractable SBN families. A lower bound on this larger class need not be attained
inside a particular SBN family.

The source review checks the following bridges.

- Binary-tree decomposition includes the incoming edge above the root and the
  singleton-core case. At a vertex with one shared child, the private child
  becomes an attachment; with two shared children their core roots combine.
  Decomposition decodes up to child swaps and computes literal core pruning.
  Child swaps and pruning preserve retained-label multiplicities. On valid
  distinct-label inputs, tagged disjoint private petals therefore give valid
  distinct-label supertrees.
- Local core trees can be oriented to one common plane representative without
  altering unordered topology. Decorating that representative, tagging private
  subtrees, and concatenating lists gives simultaneous literal local pruning.
  No assumption that every amalgamation has these coordinates is needed: one
  realizing tree for every compatible local tuple suffices for attainment.
- Given a sampled core, the finite conditional product is normalized. Its
  coordinate marginals are the chosen conditional laws. The actual-tree
  pushforward theorem composes this fact with literal pruning and aggregates
  duplicate output atoms. It does not assume the tree constructor is injective.
- Every core topology has a local extension, obtained by attaching the private
  leaves above the root. This supplies conditionals when an input has zero core
  mass, including an empty private petal. These choices can carry positive
  output mass and cannot simply be deleted from the optimizer's support.
- The finite-loss KL identities require support domination explicitly. Candidates
  that assign zero mass to a positive input atom have infinite objective in the
  manuscript. `Real.log 0` does not stand in for this infinite penalty.
  The generalized finite entropy equals ordinary KL on probability vectors;
  the chain rule, weighted barycenter identity, strict nonnegativity and exact
  residual identity give the stated minimum and every optimal local marginal.
  The barycenter is a probability law and dominates each positive input core.

The mathematical proof is complete for this common-core theorem. Arbitrary
overlap covers, branch lengths, pooled-sequence posterior reconstruction,
restricted-family optimization and maximum-entropy selection are additional
problems, not omitted hypotheses or obligations of this theorem. The literal
2001 proposal does not demand an exact solution to all of those stronger tasks.

The Lean boundary consists of concrete plane binary trees, the explicit
child-swap relation, attachment coordinates, and finite mass arrays. The paper
explains the passage from valid labelled unordered trees to consistent plane
core coordinates; it does not claim a formal external Newick-parser or MCMC
semantics theorem. The selected statements include the composed actual-tree
marginal result, not merely an abstract coupling identity.

All 42 original public library theorem headers, all three private helper
headers, and all 14 original submission targets are preserved. The definitions
are byte-identical to the PR. Earlier integration repairs changed proof scripts
for simplification, tuple reconstruction, finite sums and classical decidability;
the Challenge and Solution explicitly qualify the same `Tree` type. This review
changes no mathematical proof source or target. `checks/target-fidelity.json`
records the original interfaces and current source hashes.

Fresh verification passed the pinned full build, 14 target axiom audits, and an
enforcing audit of 317 library/Solution declarations. Only `propext`,
`Classical.choice`, and `Quot.sound` occur. Comparator accepted all 14 targets
under both NanoDa and Lean's default kernel in one invocation. Exact finite
replays cover 63,040 decomposition cases, 375 compatible three-petal tuples,
120 rational posterior examples and 263 missing-core fillers; a separate
implementation checks all 105 five-taxon global trees, 75 compatible local
pairs and 100 further rational examples. These finite checks corroborate the
implementation and do not replace the general proofs.

Abbas's KL pooling and Goudie et al.'s Markov melding are prior art, already
credited in the paper. The 2024 supertree article gives variational restricted
families, not this exact common-core optimizer characterization. The reviewed
sources did not establish a duplicate complete published characterization.
This is a limited source check, not a claim of exhaustive publication priority.
The original question stays **Solved by verified literature**; this unpublished
complete common-core extension stays **Claimed**. The artifact is ready for
**Verified** rather than **Partial** verification status.

The coordinating review also directly inspected the local published 2001 PDF, p.2314, continuing the Future section from p.2313. It explicitly proposes constructing large trees by combining smaller overlapping analyses. No pooled-data posterior identity or unrestricted exact optimizer is required in that proposal. Original PDF SHA-256: `123f8505d1a328fd6265b4dac52b53fcb84da6fbd9c0960a496727db975c2cea`.
