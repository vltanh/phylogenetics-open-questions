# Exact paper–Lean correspondence

The definitions are the literal interval-split matrix on `Fin n`, with all unordered pairs,
and the antiperiodic difference matrix. No spectrum, inverse identity, reconstruction guarantee
or optimizer error bound is assumed in those definitions.

| Paper statement | Source declarations | Scope |
|---|---|---|
| Theorem 1, split metric and local jump | `splitDistance_is_separation`, `splitSign_jump`, `mixed_split` | Actual split `(i,j]`; cyclic wrap included. |
| Theorem 1, compound inverse | `B_eq_mixed_basis`, `B_mul_A`, `A_mul_B` | All `n > 0`; theorem paper uses `n >= 2`. |
| Real NNLS matrix correspondence | `ofReal_realA`, `ofReal_realB`, `realB_mul_realA`, `realA_mul_realB` | Independent real definitions, not an assumed inverse. |
| Theorem 2, compound/Fourier proof | `secondCompound_mul`, `fourier_gram`, `C_fourier`, `pairFourier_unitary` | Cauchy–Binet holds for every `n`; the Fourier/unitarity statements assume `0 < n`. |
| Theorem 2, full spectral statement | `B_diagonalization`, `A_diagonalization`, `complete_singular_diagonalization`, `eigenB_norm` | Assume `0 < n`. Explicit unitary eigen/Gram diagonalizations and positive singular factors, with multiplicities indexed by all pairs. |
| Corollary 3, exact extrema | `singularB_minimum`, `singularB_maximum_even`, `singularB_maximum_odd` | Minimum assumes `2 <= n`; maxima use `n = 2*m` or `n = 2*m+1`, with `0 < m`. Each bound has attaining coordinates. |
| Corollary 3, Euclidean norms and condition number | `norm_A_exact`, `norm_B_exact_even`, `norm_B_exact_odd`, `conditionNumber_even`, `conditionNumber_odd` | `norm_A_exact` assumes `2 <= n`; parity statements assume `0 < m`. These use Mathlib's **L2 operator norm** on the complexified matrices. |
| Proposition 4, exact dual gap | `Certificates.primal_dual_identity`, `Certificates.weak_duality`, `Certificates.objective_gap_bound` | All finite real matrices, with the exact stated feasibility hypotheses. |
| Proposition 4, error bounds | `Certificates.kkt_optimal`, `Certificates.fitted_error_certificate`, `Certificates.dual_error_certificate`, `Certificates.coefficient_error_certificate` | KKT is explicit; generic coefficient version carries the paper's explicit curvature bound. |
| Proposition 4, screening | `Certificates.safe_screen` | Strict squared test and positive dual coordinate; column norm is an actual finite sum. |
| Circular certificate construction | `Certificates.circular_dual_feasible` | Uses the proved real inverse, no inverse hypothesis for the concrete matrix. |
| Circular coefficient-error application | `Certificates.complexVec_sq_norm`, `Certificates.circular_inverse_energy`, `Certificates.circular_lower_energy`, `Certificates.circular_coefficient_error` | Proves the real-vector Euclidean norm transfer; no curvature hypothesis remains. The inverse-based statements assume `0 < n` and use the proved `norm_B_exact_even/odd` for the paper's `beta_n`. |
| Proposition 5, fixed-order data stability | `Certificates.fitted_nonexpansive`, `Certificates.coefficient_stability`, `Certificates.circular_coefficient_stability` | Two explicit KKT points, possibly at the boundary; no interior-support assumption. Lean states the squared inequalities; the paper takes nonnegative square roots. The generic coefficient result states its curvature hypothesis; the circular result assumes `0 < n` and uses the proved inverse norm. |

The paper derives the singular-value multiset from the explicit positive Gram diagonalization;
the formal target is that concrete diagonalization, rather than a separately sorted Mathlib
singular-value sequence. It is a complete spectral witness, not a conditional SVD statement.
The formal matrices in this witness are complexifications of the literal real design matrices.
Real and complex singular values agree because the same real Gram matrix determines them.
The direct real-vector norm transfer needed for the NNLS bounds is additionally proved in
`complexVec_sq_norm` and `circular_inverse_energy`.

## Classical consequences outside the formal targets

- Existence of the NNLS optimum by coercivity, necessity of KKT, and uniqueness by strict convexity.
  The formalized sufficient-KKT direction and all error/screening results have exactly the stated hypotheses.
- The asymptotic expansion `kappa ~ 4 n²/pi²`, normal-equation condition number, and the routine
  scalar deduction `beta_n < 2` from the exact norm formulas.
- Interpreting the explicit positive Gram diagonalization as the singular-value multiset,
  including the standard equality of the real and complexified singular-value multisets.
- Counting separated pairs as `|S|(n-|S|)`, prefix-sum loop implementation and arithmetic operation counts.
  The generic screen uses the literal column squared norm; the Python specialization is independently checked.

These distinctions are explicit in the manuscript. They do not weaken the main compound,
diagonalization or exact-conditioning theorem. The executable Python checker and its runtime are
not claimed to be extracted from Lean.

## Verification meaning

“Source-reviewed” means mathematical proof review, comparison of statements and definitions,
inspection of the pinned Mathlib APIs, and absence-of-admissions scans. It does not imply that
the Lean elaborator or kernel accepted the source. Compilation was deliberately not run.
