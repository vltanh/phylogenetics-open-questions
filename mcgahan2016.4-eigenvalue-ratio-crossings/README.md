# One crossing for a two-rate eigenvalue ratio

Question: **`mcgahan2016.4`**. The manuscript proves the literal positive-axis crossing hypothesis in McGahan's 2016 report, for the full stated parameter range. It also proves the related zero-asymptote result from `mcgahan2016.3` as a corollary in this package.

## Result

For `0 < r < s < 1`, let

\[
\mu_r(x)=e^x\cosh((1-r)x),\qquad h=\mu_s^{-1}\circ\mu_r.
\]

For every `B > 1`, the source's function

\[
L_B(x)=\frac{h(Bx)h'(x)}{B h(x)h'(Bx)}-1
\]

has **exactly one zero on `x > 0`**, with a strict negative sign before it and a strict positive sign afterward. The companion RHS is `−(B−1)L_B`, so it has the same unique zero with opposite signs. Both functions tend to zero at infinity.

The ratio `h(x)/h(Bx)` has a single strict minimum `m`. Every horizontal line has an exactly characterized positive-axis fibre: zero points for `C<m` or `C≥1/B`, one point for `C=m`, and exactly two points for `m<C<1/B`. Both endpoint limits, at `0+` and at infinity, equal `1/B`, and the entire graph lies strictly between zero and `1/B`.

The proof's main new shape statement is that the elasticity `E(x)=xh'(x)/h(x)` has exactly one peak. The key algebraic certificate shows that `h''` is strictly log-concave wherever it is positive. It yields a unique auxiliary peak; Cauchy's mean value theorem then transfers this shape to the elasticity. No final shape or crossing hypothesis is assumed by the main Lean statements.

## Model and source fidelity

The code uses `a=1-r`, `b=1-s`, hence `0 < b < a < 1`. The inverse is defined by the actual globally bijective function `G_a(x)=x+log(cosh(ax))`; the code proves the identity with the source's moment-generating function. The report alternates lowercase `b` and uppercase `B` for its dilation parameter; this package consistently uses uppercase `B` for that parameter and proves the RHS symmetry directly from the normalized printed expression.

The conclusion concerns the **literal positive-axis analytic question**. It does not by itself establish full discrete-gamma GTR identifiability, or handle physical eigenvalue sign conventions and all remaining model parameters. No claim is made for catalogue questions `mcgahan2016.1` or `.2`.

## Files

- `docs/paper.tex`: full manuscript and the same proof chain as the Lean draft.
- `lean/RatioCrossings/Defs.lean`: canonical source functions and parameter conditions.
- `Transport.lean`: actual inverse, smoothness, derivatives and inequalities.
- `Curvature.lean`: differential equation and strict logarithmic concavity certificate.
- `Asymptotics.lean`: exact affine error, limits and the unique inflection.
- `Elasticity.lean`: entropy identity, auxiliary peak and unique elasticity peak.
- `Shape.lean`: proved generic downward-crossing and dilation lemmas.
- `Main.lean`: original crossings, ratio valley, level bound and endpoint results.
- `lean/palomar/RatioCrossings/`: independent Challenge, proof-bearing Solution, Comparator configuration and metadata.
- `checks/verify.py`: independent symbolic certificates, numerical examples and static statement checks.
- `checks/VERIFICATION.md`: exact validation status.

| Manuscript result | Main Lean declaration |
|---|---|
| Theorem 1, strict LHS signs | `single_crossing` |
| Theorem 1, unique LHS/RHS roots | `exactly_one_crossing`, `rhs_exactly_one_crossing` |
| Theorem 1, ratio valley and level bound | `ratio_valley`, `ratio_no_three_equal_levels` |
| Theorem 1, complete level fibres | `ratio_level_fibres` |
| Corollary 2, numerator limits | `lhs_rhs_limit` |
| Corollary 2, endpoint limits and strict bound | `ratio_endpoint_limits`, `ratio_below_endpoint` |
| Theorem 3, unique inflection | `unique_inflection` |
| Theorem 3, log-concavity certificate | `curvature_log_strict` |
| Theorem 4, elasticity shape | `elasticity_unimodal` |

## Validation status

**Manually reviewed Lean draft; compilation and kernel checking not run.** The proof library and Solution contain no `sorry`, `admit` or new axioms. The independent Challenge deliberately contains theorem holes. Mathematical reviewers independently checked the shape argument and algebraic certificates. Source API inspection used the pinned Mathlib revision. These checks do not establish successful Lean elaboration.

Run the available checks from this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The numerical/symbolic check script requires `sympy` and `mpmath`; the static checks use Python's standard library. Lean is pinned to `v4.37.0-rc1`, and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Comparator and the supplied axiom-audit entry point have not been run. The package is prepared for submission, with human review pending; it has not been submitted to Palomar or endorsed by the source author.
