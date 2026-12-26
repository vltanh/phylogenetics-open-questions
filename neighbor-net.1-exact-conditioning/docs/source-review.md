# Independent source review: concrete matrix and certificates

This records an independent agent review of `Core.lean` and
`Certificates.lean` against the pinned mathlib source, and of their
mathematical correspondence with the paper. **No Lean compilation or kernel
check was run.** Source review can identify errors but cannot replace
elaboration and kernel verification.

## Mathematical checks

* `A` is defined by the literal interval split `(i,j]`; the separation
  theorem proves its entries are exactly zero or one. `B` is independently
  defined as one half of the second compound of the antiperiodic difference
  matrix. Neither definition assumes an inverse identity.
* The sign-jump proof includes wraparound and adjacent indices. Expansion
  on symmetric pair-coordinate basis vectors connects the compound to
  the four-point operator before proving `B*A=1`. Finite square-matrix
  algebra gives `A*B=1`. The statements permit empty pair spaces for n=1;
  the paper's n≥2 setting is covered without an exceptional assumption.
* `realA` and `realB` are independently defined real matrices, not arbitrary
  real matrices assumed to obey a spectral formula. Entrywise
  complexification is proved, then both inverse identities are transferred
  to the reals. This closes the field mismatch between the complex spectral
  proof and the real NNLS objective.
* The certificate objective is the actual half squared residual norm.
  Feasibility and KKT hypotheses are explicit. The gap identity, weak
  duality, objective difference, fitted error, dual error, and safe screening
  were checked algebraically. In the screening argument a nonzero feasible
  optimum coordinate forces zero corresponding gradient by complementary
  slackness; Cauchy–Schwarz contradicts the strict test. The separate
  positive-dual-coordinate hypothesis is sufficient but redundant in this
  formal squared test; it causes no extra restriction on the stated paper
  test.
* `circular_dual_feasible` uses the proved concrete inverse; it does not
  assume the desired dual-feasibility conclusion. It covers every
  nonnegative `s`, including the algorithm's coordinatewise maximum.
* `fitted_nonexpansive` derives contraction of fitted values directly from
  the two KKT variational inequalities and Cauchy–Schwarz. It does not assume
  continuity or the desired stability conclusion. Generic coefficient
  bounds state their lower-curvature hypothesis explicitly.
* The concrete circular bounds need no lower-curvature hypothesis.
  `complexVec_sq_norm` identifies a real sum of squares with the squared
  complex Euclidean norm. `circular_inverse_energy` applies the actual L2
  operator inequality to `B`; `circular_lower_energy` composes it with the
  proved inverse identity. `circular_coefficient_error` and
  `circular_coefficient_stability` therefore use the concrete `‖B n‖²`.
  The spectral even/odd norm equalities replace this by the paper's exact
  `β_n²`. The scoped matrix norm is explicitly `Matrix.Norms.L2Operator`.

No circular hypothesis, changed split model, or mathematical counterexample
to these reviewed statements was found. This does not establish that the
Lean source elaborates.

## Definite draft issues corrected

1. Replaced the obsolete namespaced `Matrix.mul_eq_one_comm` by the global
   `mul_eq_one_comm`, whose matrix instance is in `Mathlib/Data/Matrix/Mul.lean`.
2. Corrected the direction of `Matrix.mulVec_mulVec` in the inverse dual
   constructor. The pinned lemma rewrites nested products to the matrix
   product, not conversely.
3. Corrected equality transport from the constructed dual gradient to the
   known feasible vector.
4. Added the missing dot-product commutation in the primal–dual identity
   and removed a dot-product rewrite with no matching term in the objective
   difference proof.
5. Made the nonnegative product needed by KKT optimality explicit, and
   expanded wraparound order checks to natural-number inequalities.

## Mathlib declarations checked in source

The local source pin is `leanprover/lean4:v4.37.0-rc1`.

| Purpose | Checked source |
|---|---|
| Matrix inverse-side equivalence and matrix instance | `Mathlib/Algebra/Group/Monoid.lean`, `Mathlib/Data/Matrix/Mul.lean` |
| Matrix-vector composition, transpose bilinear identity, subtraction | `Mathlib/Data/Matrix/Mul.lean` |
| Finite squared Cauchy–Schwarz | `Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean` |
| Monotonicity of squaring nonnegative reals | `Mathlib/Algebra/Order/GroupWithZero/Basic.lean` |
| Injective complexification and finite-sum preservation | `Mathlib/Basic/Complex/Basic.lean`, `Mathlib/Basic/Complex/BigOperators.lean` |
| Squared Euclidean norm and coordinate equivalence | `Mathlib/Analysis/InnerProductSpace/PiL2.lean` |
| Concrete L2 matrix operator norm and vector inequality | `Mathlib/Analysis/CStarAlgebra/Matrix.lean` |

## Remaining verification boundary

The spectral source has its own independent review. Standard KKT necessity
and existence of a minimizer, sharp-constant attainment for constrained
solutions, asymptotics, counting separated pairs, and prefix-sum operation
counts are mathematical arguments in the paper unless separately listed
as formal targets in `paper-lean-map.md`. Runtime statements count exact
arithmetic operations, not bit complexity. Finite Python checks test the
implementation and examples, not the all-n theorem.

Compiler, kernel, comparator and NanoDa execution remain outstanding. A
Palomar-ready package is not evidence of a completed Palomar submission or
successful external validation.
