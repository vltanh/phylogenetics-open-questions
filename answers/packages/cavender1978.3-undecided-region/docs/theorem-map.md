# Paper and Lean correspondence

All production declarations are in namespace `QuartetDesign`. The submission targets have the same names under `QuartetDesignChallenge`. No proof uses an assumed statistical coverage statement or assumed CFN probability identity.

| Paper statement or explicit ingredient | Production declaration(s) | Module |
|---|---|---|
| Literal five independent flips and four polynomial probabilities | `raw_formula` | `Model` |
| Lemma 1, multilinear corner interpolation | `corner_interpolation`, `one_site_corner_certificate` | `Model`, `Calibration` |
| Lemma 1, linear facet `q1 + 2 q2 + q3 ≤ 1/2` | `quartet_facet` | `Calibration` |
| Theorem 2, actual two-column event for both wrong topologies | `two_site_formula`, `two_site_other_wrong_topology` | `Calibration` |
| Theorem 2, exact global maximum and attaining parameters | `two_site_global_bound`, `two_site_attainment` | `Calibration` |
| Theorem 2, corner maximum and underestimate ratio | `two_site_corner_bound`, `two_site_corner_attainment`, `two_site_corner_failure` | `Calibration` |
| Theorem 3, coordinate and maximum-norm sensitivity | `corner_slope0`–`corner_slope4`, `expected_lipschitz`, `weightedDistance_le` | `Model` |
| Theorem 3, sharpness of constant 3 | `sharp_slope_identity`, `sharp_lipschitz_witness` | `Calibration` |
| Theorem 3, arbitrary-N bounded-payoff bound | `sample_lipschitz`, `sample_supnorm` | `Model` |
| Theorem 4, explicit rounding and transfer from grid to all parameters | `round_interval`, `rounded_grid`, `grid_risk_extension` | `Calibration` |
| Theorem 4, common physical rule and explicit true-topology permutation | definitions `relabel`, `topologyRisk`; `topology_grid_extension` | `Defs`, `Design` |
| Theorem 4, scale repair and objective identity | `repaired_coverage`, `abstention_scaled` | `Design` |
| Theorem 4, comparison with every uniformly valid rule | `grid_design_sandwich` | `Design` |
| Theorem 4, sufficient mesh for epsilon accuracy | `grid_error_le_epsilon` | `Design` |
| Theorem 5, shared boundary law and lower bound | `sample_zero`, `common_law_lower_bound`, `minimax_lower_bound` | `Design` |
| Theorem 5, attaining rule for every N | `minimax_attainment` | `Design` |
| Lemma 6, squared grid | `posterior_grid`, `bernstein_grid` | `Design` |
| Theorem 7, uniform risk and weighted objective | `sample_bernstein`, `square_grid_transfer`, `square_risk`, `square_mesh`, `square_design` | `Design` |
| Theorem 8, pairwise regret | `regret_transfer`, `regret_lower` | `Design` |
| Theorem 9, one-site constraints | `oracle_envelope`, `regret_one_lower`, `regret_one_witness` | `Design` |

## Exact formal boundary

Lean derives nonnegative coefficients from the quartet experiment, proves the multiplicative risk and weighted design bounds and transfers each regret comparison. It verifies the one-site envelope inequalities and symmetric witness conditions. The law-by-law reduction, interpolation of oracle witnesses and linear program implementation are outside these targets.

The statistical statements are proved for a general finite encoding `encode : List Outcome → S`, with one physical rule `S → Fin 3 → ℝ`. For topology `i`, the model first maps the base observations through `relabel i`, then uses this same encoder and rule. The count-based paper uses the ordinary parsimony-count encoder. Outside length N, its finite extension may be arbitrary; the length-N experiment never evaluates it there.

`grid_design_sandwich` assumes a **finite-grid optimum**, explicitly including its rule-simplex validity, grid feasibility and minimizing property. It proves exact coverage and comparisons against every original-model valid rule. It does not assume uniform coverage of that input, the desired objective interval, or a CFN sensitivity estimate. Those are proved from the literal model.

Standard finite multinomial counting, existence/bit complexity of rational LP optima, the Python simplex algorithm's implementation and the unnumbered continuity observations are background/algorithmic applications outside the numbered formal targets. The executable solver emits exact primal/dual certificates that are checked independently in rational arithmetic. The paper's use of `U*` is a restatement of the formal comparison against every feasible rule plus the repaired rule's feasibility.

The formal development defines the model with root state zero. The observed parsimony class is unchanged by complementing all leaves, so the same observation experiment applies to an arbitrary root distribution. This elementary semantic observation is stated in the paper; no root-distribution identifiability claim is made.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
