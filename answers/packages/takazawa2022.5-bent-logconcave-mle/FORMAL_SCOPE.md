# Formal scope and paper correspondence

**Partial; proof draft source-reviewed but uncompiled.** `Lean 4.37.0-rc1` and Mathlib tag `v4.37.0-rc1`, resolved commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, are pinned. No elaboration or kernel acceptance is asserted.

## What the definitions mean

`SecantBound` is the minimum of the two weighted endpoint expressions in Takazawa–Sei §3.3, equation (18), generalized from bend factor two to `κ ≥ 1`. `BendPair` is its proved, algebraically equivalent disjunction of two linear secant inequalities. `BentFamily` quantifies over all secants on every distinct pair of rays; no differentiability or finite active set is assumed.

`StarBent` and `StarScaled` are actual ray-profile classes. They require concavity on each supported interval, a common origin value, and the corresponding inequalities for every positive-radius pair. Their finite union and component convexity are proved. `ScaledFamily` is not an arbitrary family supplied with the desired set identity as a hypothesis. The geometric interpretation as stretching one ray uses the elementary coordinate representation of a metric star; `glue_first_piece` supplies the numerical geodesic interpolation step.

`branchMass` is a literal Lebesgue interval integral of two specified exponential affine functions. Its continuity, positivity, strict convexity, bounds, coercivity, and unique branch minimizer are proved in the source draft. No unspecified normalizer, minimizer, derivative sign, uniqueness oracle, or analytic interface is assumed.

`TwoArmProfile` carries two continuous concave log profiles, equal values at the origin, the observed endpoint heights, the source bend inequality at **every** pair of radii in `(0,1]`, and nonnegative mass outside the two sampled unit intervals. `densityMass` is the actual interval integral plus that remaining mass. An admissible full density with positive likelihood restricts to one of these profiles. This is a useful relaxation: arbitrary nonnegative remaining mass is not claimed to extend to an admissible full density.

The pointwise envelope bounds apply to this entire relaxation and therefore to every true density. Equality forces the two envelope logs and zero remaining mass. The envelope witnesses are themselves admissible full densities: `sourceLogs`, `sourceRadii`, and `supportedDensity` construct the three-ray functions, check the common origin and full bend rule, and set the unused positive ray and all tails to zero. Their supported interval integral is one. Thus the global optima are attained in the original class, and the relaxation does not change the optimal value or its attaining profiles.

The full-ray measure is represented by the sum of the Lebesgue ray integrals; the common origin is a null set. The file checks the finite supported integral and zero tails explicitly. It does not construct a separate quotient-topological BHV space in Lean. The standard facts that finite concave upper-semicontinuous logs on these closed intervals are continuous, and that zero extension has the specified supported hypograph, are the coordinate interpretation used in the manuscript.

## Numbered results

Canonical namespace: `BentLikelihood`. Palomar namespace: `BentLikelihoodChallenge`.

| Paper result | Principal canonical declarations |
| --- | --- |
| Lemma 2.1: source secant equivalence and sign orientation | `secant_bound_iff`, `no_two_positive`, `oriented_pair` |
| Theorem 2.2: finite union, convex components | `bent_iff_union_scaled`, `star_exact_union`, `star_scaled_convex`, `glue_first_piece` |
| Corollary 2.3: exact finite reduction | `optimal_over_star_union` |
| Proposition 2.4: failure of convexity | `pair_midpoint_counterexample`, `affine_star_iff`, `affine_star_nonconvex` |
| Proposition 3.1: minimal center and tent envelopes | `profile_center_lower`, `profile_envelope_lower`, `envelopeProfile` |
| Theorem 3.2: global bound, attainment, equality and optimizer equivalence | `profile_mass_lower`, `profile_likelihood_bound`, `profile_equality`, `feasible_envelope`, `feasible_bound`, `likelihood_optimal_iff` |
| Lemma 4.1: normalizer analysis | `mass_continuous`, `mass_pos`, `mass_strictConvex`, `mass_linear_lower`, `mass_quadratic_upper`, `mass_coercive_lower`, `branch_min_exists_unique` |
| Proposition 4.2: exact orientation phase transition | `explicit_improvement`, `branch_zero_min_iff`, `branch_positive_min` |
| Theorem 4.3: all weighted two-point optima | `orientation_strict`, `equal_weight_minimizers`, `heavier_endpoint_unique`, `ordinary_equal_weights_unique`, `equal_weight_complete`, `signed_mass_swap` |
| Corollary 4.4: original parameter two global MLEs | `source_nonunique`, `positive_arm_densities_differ` |
| Actual source-star realization in Section 3 | `source_logs_bent`, `source_density_common_origin`, `source_density_zero_unused`, `source_density_zero_tail`, `source_density_interval_mass`, `source_density_normalized` |

The negative-weight-imbalance case follows by swapping the two profiles (`feasible_swap`, `signed_mass_swap`); it is not assumed by symmetry without a source declaration. Equality is pointwise on the supported intervals because profiles are continuous. The distinct optima differ on every positive-radius point of a sampled arm, hence are distinct as densities up to almost-everywhere equality as well.

## Deliberately outside the formal claims

- Higher-dimensional BHV boundary bending or a naive pointwise extension on a positive-dimensional spine.
- Almost-sure uniqueness or nonuniqueness under random sampling. The equal-radius tied sample is a null event under independent absolutely continuous sampling.
- General-sample existence beyond the two-point result. The finite-union optimization theorem compares attained component fits; it does not manufacture existence of every component fit.
- A finite-bit exact method for arbitrary transcendental optima.
- Instruction-level verification of the Python SLSQP solver. The ordinary finite tent representation and analytic segment integration used in that solver are established background; their floating-point implementation is separately checked.
- Any claim that source-level absence of holes guarantees Lean elaboration. All API and tactic proofs remain draft source until compiled.

## Independent challenge

`Challenge.lean` imports only Mathlib, reproduces the canonical definitions, and contains 40 target theorem statements with deliberate proof holes. It imports no project proof module. `Solution.lean` imports only Mathlib and replays all canonical modules with full proof bodies in the challenge namespace. The synchronization script checks complete definition/proof copies and every exported theorem signature; `source-sync.json` records source hashes.

The comparator permits only `propext`, `Quot.sound`, and `Classical.choice` and requests NanoDa. These are intended restrictions, not executed audit results. `scripts/Audit.lean` is ready for a future axiom audit. No challenge hole occurs in the canonical modules or Solution.
