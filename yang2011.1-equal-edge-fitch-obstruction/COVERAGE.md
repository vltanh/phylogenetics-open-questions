# Paper / Lean correspondence

The manuscript and formal statements use the same four-leaf topology, identical
edge matrices, root-conditioned state 0, and uniform final tie rule. The
probability expression is computed from generated literal equality histories;
the cubic gap is derived, never assumed as an input hypothesis.

| Paper claim | Lean declaration(s) | Scope |
| --- | --- | --- |
| Vertex histories and root-set payoff, Section 3 | `history_count`, `pattern_bounds`, `payoff_exact` | All 877 explicit canonical histories; literal intersections and unions. |
| Proposition 3, payoff and mass tables | `score_histogram_exact`, `mass_histogram_exact` | Full finite table equalities via `decide`, not `native_decide`. |
| Regrouped finite probability law | `accuracy_grouped`, `mass_grouped` | Exact generated histories and colour multiplicities. |
| Proposition 3, total probability one | `normalized_mass`, `physical_mass` | All natural alphabet sizes >=2, including zero multiplicity for impossible patterns. |
| Nonnegative physical edge/channel laws | `physical_channel`, `weights_nonnegative` | `0<=x<=1`; all canonical history probabilities nonnegative. |
| Single-leaf formula | `single_leaf_formula` | Two equal edges. |
| Theorem 1, exact cubic comparison | `accuracy_formula`, `sign_criterion` | Every alphabet >=2 and every physical retention; the polynomial identity holds for all real x. |
| Theorem 2, positive side | `cubic_small_alphabet`, `dominance_through_122`, `strict_dominance_through_122` | Whole interval, with exact rational square/concavity certificates. |
| Theorem 2, counterexample family and sharp cutoff | `fixed_signal_formula`, `uniform_counterexamples`, `sharp_alphabet_cutoff` | Every integer alphabet >=123; no height-general cutoff is claimed. |
| Theorem 2, exact first witness | `witness_123` | Exact rational probabilities, not rounded numerical comparisons. |
| Theorem 4, quantitative large-alphabet bound | `alphabet_limit_error` | Universal real-parameter inequality for r>=2. |

## Explicit semantic / verification boundaries

The Lean probability representation is the finite canonical-history law. The
paper proves by elementary counting that each such history represents exactly
`(r−1)_k` conventional labelled assignments. A separate Lean bijection between
colour assignments and the canonical-history quotient is not supplied. Python
checks the multiplicities against all 67,170 labelled assignments for alphabets
2 through 6. The formal statements do not take any assumed cubic identity or
assumed accuracy inequality as a hypothesis.

The alternative child-set derivation is an independent mathematical and symbolic
review, not a separate Lean development. The convergence sentence in Theorem 4
is the ordinary analytic consequence of its formal `constant/r` bound; no Lean
`Tendsto` theorem is claimed. Physical channel normalization and nonnegativity
are formalized; equivalence to a continuous-time exponential parametrization is
background interpretation.

These are source-reviewed proof drafts. All implementation and Solution files
are admission-free in source, but none has been compiled here. The Challenge
contains deliberate independent proof placeholders. Static identity checks of
Challenge/Solution statements are not substitutes for kernel or axiom checks.
