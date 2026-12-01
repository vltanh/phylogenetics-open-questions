# Theorem correspondence and verification

Every numbered new statement in the paper concerns explicit finite kernels. `PopulationCalibration.Main` contains the source proofs; the independent `PopulationCalibration.Challenge` copies the definitions and lists the same target signatures. `PopulationCalibration.Solution` supplies wrappers around the source proofs. The Comparator namespace is `PopulationCalibrationChallenge`.

| Paper | Source theorem names | Exact content |
|---|---|---|
| Proposition 1 | `response_pos`, `response_identity`, `effective_calibrates`, `effective_zero` | Positive transform, normalization identity, exact calibration, arithmetic mean at zero |
| Theorem 2 | `within_gap`, `within_ge_response`, `within_gt_response`, `within_eq_iff_constant`, `no_common_calibration` | Double-sum gap, nonnegativity/strictness, equality classification, no common constant |
| Theorem 2 proof | `pair_gap_identity` | Rational kernel difference is the displayed square quotient |
| Proposition 3 | `within_fast` | Exact two-transform formula |
| Theorem 4 | `effective_difference`, `effective_strict_decrease` | Finite-difference square identity and strict monotonicity |
| Proposition 5 | `two_point_effective`, `two_point_calibration`, `two_point_geometric_identity`, `two_point_geometric_iff` | Actual effective-ratio formula, calibration, geometric crossover and its equivalence |
| Theorem 6 | `fixed_rate_families`, `geometric_family_means`, `geometric_ratios_unbounded`, `no_uniform_geometric_factor` | Family formulas/bounds, positive geometric-mean witnesses, ratio bounds, explicit universal/existential unboundedness |

There are 21 targets. Additional helper theorems prove finite-sum linearity, covariance symmetrization, and positivity; they introduce no hidden hypotheses. Strict finite-law statements assume every represented weight is positive. Zero-weight support points can be deleted before applying them. The general finite-difference statement does not require normalized weights because its ratio is invariant under scaling them.

## What was checked

- Mathematical algebra: finite-sum symmetrization, rational kernels, positivity/equality cases, mutation finite differences, and the two fixed-rate families were rederived by separate agents.
- Exact arithmetic: `checks/verify.py` passed 372 finite laws, 3,348 kernel cases, 1,116 rate comparisons, and 100 growing-family cases. Inputs and all arithmetic use Python `Fraction`.
- Independent computation: the checker evaluates the conditional terminal/root pair kernel by double enumeration and checks it against the single-sum and fast expressions, avoiding reliance only on one copied formula.
- Statement fidelity: `lean/scripts/sync_challenge_defs.py` compares all target signatures and copied definitions byte for byte, and checks source files for proof holes and added axiom/unsafe declarations. Only the Challenge contains deliberate holes.
- Packaging: the metadata validates against the official `formalization.yaml` v0.4 JSON schema. The archive manifest records SHA-256 hashes; `checks/package.py --check` checks archive membership and bytes against the files.
- Document: the TeX source was compiled to PDF, and rendered pages were visually inspected for clipping and equation/table overflow.

These checks support an **audited, uncompiled Lean draft**. They do not establish that every tactic elaborates against the pinned Mathlib version. No `lake build`, Lean interpreter, kernel, Comparator, NanoDa, or Palomar service was invoked. Standard axioms are conservatively listed as permitted, not reported as measured dependencies. `lean/scripts/Audit.lean` is provided for a later actual axiom audit.

## Exact boundary of the formalization

The paper's numbered algebraic claims and the Lean target statements match. The biological interpretation, elementary exponential integration, and affine JC transformation are stated background; their probability-space semantics are not encoded. The operation-count explanation follows directly by counting terms in the displayed formulas, and is not a separate Lean complexity theorem. The fixed-scale result quantifies multiplicative **population-calibration** error, not ASD error near saturation.

Schema validity and a complete archive mean the package is prepared for the submission workflow. They do not imply formal acceptance or successful comparator verification. Any submission should retain the uncompiled status until the missing checks have actually been run.
