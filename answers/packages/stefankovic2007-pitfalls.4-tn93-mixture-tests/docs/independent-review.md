# Independent mathematical and source review

Reviewed on 2026-11-30 by a separate coordinating research agent. This is a source review and exact-arithmetic audit, **not Lean elaboration or kernel verification**.

## Outcome

No unresolved mathematical error was found in the three numbered paper theorems, their explicit TN93/HKY scope, the finite-mixture separation argument, or the estimator's deterministic convergence argument after the corrections below. The literature establishes the underlying invariants; the package correctly treats its answer as a literature-derived resolution. A further independent agent reviewed the kernel/quartet finite-sum arguments and reported no remaining concrete defect after the same corrections.

## Source and model scope

The original long paper's Definition 1 fixes one stationary vector for the transition set; Section 1.2 draws every component's matrices from that same set. This was independently checked in the full author PDF. The restriction is therefore faithful to the catalogue question's framework.

The 2024 source was independently inspected at Proposition 5.11, equation (5.4), and Section 6. Its relevant topology coordinates agree with the present purine/pyrimidine contrasts after scaling and leaf relabelling. The package's strict positivity argument applies to the positive continuous-time domain. It does not rely on genericity or permit cancellation of a positive component signal by nonnegative weights.

The three-topology score formula was checked directly: conditional expectation along each pendant edge multiplies its contrast by the corresponding eigenvalue; crossed cherries have the zero product of disjoint-support contrasts; the matching topology reduces to a positive cross-block internal transition. This proves the displayed formula for the actual 256-pattern hidden-state law.

Unknown common composition is handled correctly. Every leaf marginal is the shared stationary vector. Equality of laws with two potentially different common vectors first identifies those vectors, after which the topology contradiction applies.

## Paper and Lean correspondence

| Paper claim | Reviewed Lean source |
| --- | --- |
| Explicit nonnegative stochastic reversible kernel | `kernel_nonnegative`, `kernel_row_sum`, `detailed_balance`, `stationary_kernel` |
| Continuous-time spectral values lie in the admitted domain | `weighted_exp_bound`, `tn93_edge_admissible`, `tn93_edge_strict` |
| Theorem 1: actual quartet score identity | `expectation_factor`, `acted_contrasts`, `quartet_score_exact`, `internal_moment` |
| Positivity under the paper's weak conditions | `resolvingFactor_pos_of_conditions`; positive pendant factor and internal `h<1` suffice |
| Theorem 2: every finite mixture has the correct unique positive score | `finite_mixture_score_exact`, `mixture_detects_of_conditions` |
| Probability law and composition recovery | `quartet_probability_nonnegative`, `quartet_probability_sum_one`, `quartet_leaf_marginal`, mixture counterparts |
| No equal laws on different topologies, even with initially different common compositions | `mixture_stationary_identifiable`, `mixture_topology_identifiable_of_conditions` |
| Deterministic finite error margin | `score_margin_stability` |
| Theorem 3: convergent empirical laws plus vanishing smoothing give eventual correct selection | `score_tendsto`, `smoothed_stationary_tendsto`, `score_eventual_argmax`, `mixture_empirical_eventually` |

The source defines the hidden-state distribution and sums over it; it does not assume the desired score signature as a definition of the model. Zero mixture weights and arbitrary finite class counts are allowed. Theorem 3 and `mixture_empirical_eventually` both use the stricter all-edge domain, entrywise convergence of arbitrary pattern tables, and arbitrary real smoothing values tending to zero. The practical half-count estimator corresponds exactly to smoothing `1/(8N)` in the normalized pooled-frequency formula.

The exponential transition formula and its interpretation as the classical TN93 continuous-time model are credited mathematical background. The source proves its explicit spectral parameter admissibility; it does not formalize a general matrix-exponential theory. General-tree reconstruction from all induced quartets is the cited existing tree theorem, not a Lean formalization in this quartet package. The probabilistic strong law is likewise external background; the formalized asymptotic statement is deterministic and conditional on empirical convergence.

## Executed verification

The following were run independently in this directory:

1. `python checks/verify.py` — passed, including its final display-overflow regression. This constructs ten rational TN93 kernels, six complete 256-pattern quartet laws, all leaf marginals, three two-component mixtures, and the collapsed-internal-edge boundary. It verifies exact positivity/zero signatures using rational arithmetic.
2. `python checks/infer_quartet.py --counts checks/example_counts.json` — passed. The unknown-composition estimator selected `12|34`. Approximate scores were `0.0169905436`, `6.94445e-7`, and `1.49306e-6`; exact rational scores were also returned.
3. Static scan of the six implementation modules `Defs`, `Kernel`, `Quartet`, `Mixture`, `Stability`, and `Main` — no source admissions or custom axioms found.

Selected API names and signatures were checked against the pinned Mathlib source, including `Real.convexOn_exp`, `Filter.Tendsto.div`, `tendsto_finsetSum`, `Filter.eventually_all`, and `tendsto_order`. The actual inverse-frequency continuity argument needs only nonzero limiting frequencies, as stated.

## Findings corrected during review

- The spectral-domain comment was weakened from a claim to characterize all stochastic kernels to a sufficient-domain statement. Stochastic kernels can have negative eigenvalues outside the domain used here.
- The quartet product-sum proof was changed to avoid depending on an ambiguous expansion order.
- The final score factorization now explicitly normalizes associativity instead of using definitional equality.
- Weak positivity wrappers were added so that the formal theorem matches the paper's positive-pendant-factor/internal-`h<1` conditions.
- The pooled-frequency convergence proof now rewrites the recovered marginal in the forward direction after fixing its target expression.
- Valid supplied frequencies outside floating-point range no longer destroy exact decisions. The checker includes a `10^-400` frequency example; approximate display may be null while exact scores and the winner remain available.

## Limits of this review

Lean/Lake compilation, elaboration, kernel checking, transitive axiom auditing, Comparator/NanoDa, external Palomar submission, and human peer review were not performed. Exact arithmetic examples support implementation correspondence but do not replace the general proofs. Document rendering, metadata schema validation, and archive integrity are handled separately by the coordinating agent and are not certified by this note.

