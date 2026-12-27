# Independent source review: concrete matrix and certificates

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
  to the reals. The spectral norm therefore bounds the real NNLS error.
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

## Scope

Standard KKT necessity
and existence of a minimizer, sharp-constant attainment for constrained
solutions, asymptotics, counting separated pairs, and prefix-sum operation
counts are mathematical arguments in the paper unless separately listed
as formal targets in `paper-lean-map.md`. Runtime statements count exact
arithmetic operations, not bit complexity. Finite Python checks test the
implementation and examples, not the all-n theorem.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
