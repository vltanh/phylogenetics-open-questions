# Independent ATR basis and tensor-source review

The old-invariants agent independently reviewed `ATRSpan/ExplicitBasis.lean`
and `ATRSpan/TensorAssembly.lean` against Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. This is source review only;
Lean elaboration and kernel replay were not run.

## Mathematical findings

- The explicit weighted Householder vectors are centered, orthonormal and
  complete for every strictly positive normalized composition.
- A largest-probability anchor makes every diagonal third moment positive
  when the state count is at least three. The numerator factorization uses
  both maximality and the strictly positive mass of a third state.
- Every off-diagonal third moment is negative. No unproved generic-position
  hypothesis is required.
- Tensor assembly expands the centered coordinate functions in that complete
  basis. For two-coordinate terms, pair symmetry and polarization of centered
  squares give the required symmetric tensors. Higher interactions are
  reduced to explicit basis tensors. The assembly theorem explicitly takes
  generator membership and leaves its genuine-tree instantiation to the
  model construction; it does not claim that instantiation as an assumption-free
  conclusion on its own.

## Source corrections and API checks

- Added `Finset.sum_add_distrib` to the indicator-sum simplification in
  `two_weights_lt_one`; it is not a global simp theorem at the pin.
- Normalized the positivity hypothesis with the same equality used to
  simplify each repeated-index third-moment branch before `linarith`.
- Made the tensor polarization sum identity unfold its two local sums
  explicitly and removed a potentially redundant trailing `rfl`.
- Checked `Finset.add_sum_erase`, `Fintype.sum_eq_add_sum_subtype_ne`,
  `Finset.exists_max_image`, `Finset.prod_coe_sort`, `Finset.card_eq_two`,
  `MultilinearMap.pi`, `compLinearMap_apply`, `map_sum`, `map_smul_univ`
  and `mkPiAlgebra` in the pinned sources. Their signatures and orientations
  agree with these uses.

The independent rational checker was rerun: 183 strictly positive rational
unit-weight compositions with three through eight states, checking 34,573
exact identities and signs, all passed. These finite checks supplement the
symbolic argument and do not establish Lean elaboration or replace proof.

## Independent final span and nonsingular-domain review

The SPIn research agent separately reviewed `ATRSpan/Span.lean`,
`ATRSpan/Variable.lean`, `ATRSpan/Nonsingular.lean`, and the subsequent
`SBDSpan/Nonsingular.lean` against the same Mathlib pin. No compilation,
elaboration, kernel replay, or executed axiom inventory was performed.

### Conclusions and scope

- No definite mathematical flaw or hidden assumption of the desired span
  equality was found. The ATR assembly instantiates its generator hypotheses
  with the actual tree witnesses and the explicitly proved complete basis
  whose third moments are nonzero. The final theorem does not retain a
  genericity or generator-membership hypothesis.
- The ATR characterization concerns the span over all labelled binary tree
  shapes, for nonempty taxon sets, at least three states, and strictly positive
  normalized fixed composition. It is not a fixed-topology characterization.
  The nonempty-taxon and state-count hypotheses are present and material.
- Allowing composition to vary leaves common singleton marginals and symmetric
  pair marginals. The proof subtracts the diagonal tensor of the common
  marginal, placing the zero-mass residual in a proved fixed-composition span.
  Positive tilted compositions explicitly span the diagonal part.
- Every normalized affine conclusion uses finite **signed** combinations.
  Generator mass one forces the coefficient sum to be one; no convex-mixture
  membership or nonnegative coefficient representation is inferred.

### Nonsingular bridges

For both ATR trees and SBD stars, the family `(1-t)M+tI` preserves the stated
model conditions for `0<t<1`. In the ATR case it also preserves reversibility
and pairwise commutation. The product of edge determinant polynomials is
nonzero because its value at `t=1` is one. Removing its finitely many roots
leaves an infinite admissible parameter set.

Every pattern probability is an actual finite polynomial along this family.
A linear functional annihilating its nonsingular values gives a scalar
polynomial with infinitely many roots, hence also vanishes at `t=0`.
The dual-annihilator identity then places the original law in the algebraic
span. This proves an exact finite-linear-combination statement, without
declaring the model closed or adding limiting distributions as generators.
The SBD fixed, uniform-binary, and variable-composition affine consequences
correctly follow from the corresponding existing span characterizations.

### Source checks

Checked the pinned signatures and directions of `RingHom.map_det`, matrix
entry mapping, polynomial evaluation of finite sums/products,
`Polynomial.finite_setOfPred_isRoot`, `Polynomial.eq_zero_of_infinite_isRoot`,
`Set.Ioo_infinite`, `Set.Infinite.sdiff`, `LinearMap.pi_apply_eq_sum_univ`,
`Submodule.mem_dualAnnihilator`,
`Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff`,
`Submodule.mem_span_iff_exists_finset_subset`, and the scalar/additive
closure lemmas for `Commute`.

The evaluation and simplification steps in `star_mem_nonsingularStarSpan`
were checked against their definitions: the excluded root condition yields
every individual edge determinant nonzero, and evaluation at zero returns
the original star law. No definite type/API defect requiring a source edit
was found. The reviewed proof modules contain no source admissions or custom
axiom declarations. Compilation remains an outstanding verification step.

## Independent final comb and observable-marginal review

A second research agent reviewed `ATRSpan/Modes.lean`, `Comb.lean`,
`Witnesses.lean`, and `TreeUpper.lean` after the latent-state tree-law update.
The review found no definite mathematical or source/API defect requiring an
edit. No compilation or elaboration was performed.

The checked lower-bound chain is the exact finite edgewise expansion into
positive commuting kernels, the planted-comb contraction into actual local
moments, its quadratic root factor, and the relabeling of any three selected
taxa to the comb endpoints. The pair witness has the correct quadratic-moment
power and handles the zero contrast separately. The existence and use of
label bijections were checked against the pinned signatures of
`Equiv.Perm.exists_extending_pair`, `Finset.two_lt_card_iff`,
`Fintype.one_lt_card_iff`, and `Equiv.prod_comp`.

For the upper bound, the single-leaf expectation recursion, restriction to a
subtree under stationarity, and cross-subtree pair formula follow from the
actual finite tree law. Pair symmetry uses reversibility and commutation of
the two path products; neither property is omitted. The relabeling and
submodule arguments preserve these constraints. This source review does not
replace kernel verification.
