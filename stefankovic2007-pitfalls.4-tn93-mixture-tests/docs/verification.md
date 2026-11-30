# Paper, proof and verification inventory

## Status

**Claimed, literature-derived resolution** in the original common-composition TN93/HKY setting. The mathematical argument and Lean source were reviewed by independent agents. **The Lean project is an uncompiled proof draft.** Its compiler, kernel axiom audit and Palomar comparator have not been run.

All numbered paper results have matching proof scripts. Every score identity starts from the explicit transition kernel and the actual sum over the two hidden quartet states. A positive-score signature is a conclusion, not an assumption defining the model.

## Paper-to-Lean correspondence

All library names below belong to namespace `TN93Mixture`.

| Paper statement | Proof declarations | Scope |
| --- | --- | --- |
| Explicit stochastic family | `kernel_row_sum`, `kernel_nonnegative`, `detailed_balance`, `stationary_kernel` | Positive normalized composition; the displayed sufficient spectral inequalities give nonnegative rows summing to one. |
| Ordinary TN93 inclusion | `tn93_edge_admissible`, `tn93_edge_strict` | The explicit exponential TN93 parameters satisfy the stochastic bounds by convexity of the exponential. Positive transversion rate and time give a strict resolving edge. |
| Eigenvector calculations | `eigen_u`, `eigen_v`, `disjoint_uv`, `internal_moment` | Proved from the four-state transition formula. |
| Actual quartet probability law | `expectation_factor`, `quartet_probability_nonnegative`, `quartet_probability_sum_one`, `quartet_leaf_marginal` | Finite hidden-state sums; no assumed expectation certificate. |
| **Theorem 1: exact signature** | `quartet_score_exact`, `resolvingFactor_pos_of_conditions` | All nine generating-topology/test-topology combinations; positivity needs only the relevant positive pendant product and internal `h < 1`. |
| **Theorem 2: all finite mixtures** | `finite_mixture_score_exact`, `mixture_detects_of_conditions`, `mixture_topology_identifiable_of_conditions` | Arbitrary finite component counts and nonnegative weights summing to one. No genericity exclusion. |
| Mixture probabilities | `mixture_probability_nonnegative`, `mixture_probability_sum_one` | Valid component laws and mixing weights produce a valid law. |
| Recovery of unknown common composition | `mixture_leaf_marginal`, `mixture_pooled_stationary`, `mixture_stationary_identifiable` | Equality of observable laws first forces equality of their putative common compositions. |
| Positive-rate TN93 specialization | `mixture_detects`, `mixture_topology_identifiable` | Convenient strict-edge wrappers for the general positive-factor results. HKY specializes the explicit TN93 definition by setting its two transition-rate parameters equal. |
| Deterministic margin guarantee | `score_margin_stability` | If each score error is less than half the true positive gap, the correct topology is the unique maximizer. |
| **Theorem 3: pathwise consistency** | `score_tendsto`, `pooled_stationary_tendsto`, `smoothed_stationary_tendsto`, `score_eventual_argmax`, `mixture_empirical_eventually` | Entrywise convergence of any input tables to the true mixture and any smoothing sequence tending to zero imply eventual correct selection. |

The algorithm's half-pseudocount pooling is `smoothedStationary` with `ε_N = 1/(8N)`. The pathwise theorem permits arbitrary such vanishing smoothing. It does not assume that the approximating input tables already have the correct score signature.

## External background boundary

Two standard deductions in the prose are explicitly outside the Lean target:

- The existing combinatorial theorem that all quartet restrictions determine a binary tree, used to pass from the formally treated quartet problem to the original arbitrary-tree question.
- The probabilistic strong law for empirical pattern frequencies, used to pass from the formal deterministic convergence theorem to almost-sure consistency under iid sampling.

Neither deduction is inserted as a custom axiom in the Lean library. The model's standard CTMC interpretation uses the explicitly stated TN93 transition formula; the code proves its stochasticity and the exponential-parameter inclusion directly. It does not prove equality of that formula with the matrix exponential `Matrix.exp (t Q)` of a generator.

## Source review and reproducible checks

Review covered the finite-state formulas, four-state sums, all three quartet splits, mixture linearity and positivity, stationary marginals, the distinct-common-composition case, and the deterministic limit argument. Pinned Mathlib signatures for convexity of `exp`, finite-sum convergence, division limits and eventual order bounds were checked against source. Issues found during independent review were corrected before handoff.

Run these commands from the question directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The arithmetic checker constructs genuine rational TN93 kernels and complete 256-pattern laws. Its finite examples supplement the universal proofs. The second script checks copied definitions and every Challenge/Solution theorem signature against the library; it also scans the library and Solution for proof placeholders and custom axioms.

The project pins Lean `v4.37.0-rc1` and mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, following the requested reference layout. A later reviewer can compile and inspect kernel dependencies with:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

## Palomar environments

The package has **33 target declarations**. `Challenge.lean` imports only Mathlib, then duplicates `Defs.lean` verbatim with its import removed. Its deliberate proof holes are confined to the challenge environment. `Solution.lean` imports the complete library and has identical theorem signatures with proof terms forwarding to the corresponding library declarations. The generator checks this exact correspondence.

`comparator.json` permits only the standard axioms `propext`, `Quot.sound` and `Classical.choice`. This permission list is not a reported kernel dependency list. `formalization.yaml` follows schema v0.4 and records the prior published invariants, agent review, scope and uncompiled status. No external submission or acceptance is claimed.
