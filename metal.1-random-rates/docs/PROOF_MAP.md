# Paper and Lean alignment

The paper and proof draft use the same finite scalar model. Each rate law has positive atom weights summing to one and nonnegative rate atoms. Population durations are nonnegative and coalescence rates positive. Environment laws may differ by population; their independent draws at different loci use the same laws.

The proof draft has been inspected at source level. It has not been elaborated, compiled or kernel checked. All theorem bodies in the proof library and independent Solution are supplied, and no custom axioms are declared. The Challenge alone deliberately replaces theorem bodies with `sorry`.

## Definitions and generative boundary

| Mathematical object | Lean definition | Meaning |
| --- | --- | --- |
| Finite rate distribution | `RateLaw` | Positive finite atom weights, normalized, and nonnegative rates |
| Scalar finite expectation | `mean` | Actual weighted sum over the rate atoms |
| One-lineage attenuation | `pass`, `edgePass` | `exp (−r t)` and its finite expectation |
| Two-lineage continuation | `singleNext`, `nextFactor` | Evaluated exponential coalescence formula and its finite expectation |
| Infinite root factor | `rootFactor` | Finite mean of `c / (c + 2r)` |
| Iterated ancestral factor | `ancestralFactor` | Youngest-to-oldest list recurrence, terminating at the root factor |
| Independent path law | `pathExpectation`, `pairExpectation` | Nested sums over the separate population draws |
| Product of means | `pathAttenuation` | Product of the population attenuation means |
| Effective edge length | `edgeLength` | Negative log attenuation plus the child/parent half-log potential difference |
| Path construction | `decoratePath` | Assigns the actual internal factors and the terminal leaf potential one |
| Normalized METAL distance | `jcDistance` | Negative logarithm of the scalar correlation |
| NJ criterion and reduction | `njQ`, `njReduced` | Literal finite row sums and standard reduction formula |

The source starts from the evaluated two-lineage exponential formulas. The identification of those formulas with the standard MSC pair marginal and the evaluation of its density integral are credited background, not formalized integral theorems. The independent finite expectation is defined and factorized explicitly; the core theorem does not assume a tree metric or the desired correlation factorization.

## Numbered results

| Paper | Formal statements and proof route | Scope |
| --- | --- | --- |
| Lemma 1, single-population gain | `single_floor`, `single_ge`, `single_gt_of_parent`, `single_gt_of_rate`; auxiliary `early_lower`, `early_strict` use the exponential tangent inequalities | Same scalar hypotheses and two strictness cases as the paper |
| Theorem 2, factorization and additivity | `pair_factorization`, `metricPath_telescope`, `constructed_pair_metric`; `variance_identity`, `mixture_gain_identity`, `population_edge_nonneg`, `pendant_edge_nonneg` | Actual independent finite expectations, constructive path potentials and nonnegative lengths; labeled-tree path combinatorics is the external interpretation |
| Theorem 2, every zero-edge case | `nextFactor_equality_iff`, `population_edge_zero_iff`, `rootFactor_one_iff`, `nextFactor_one_iff`, `ancestralFactor_one_iff`, `positive_edge_from_informative_root` | Positive-duration edge; exact local equality and iterated ancestral criterion |
| Theorem 3, parameter envelopes | `equilibrium_bounds`, `ancestralFactor_interval`, `edgeLength_quantitative`, `uniform_internal_lower`, `uniform_pair_lower` | Includes the literal formulas for the uniform internal-edge margin and correlation bound |
| Lemma 4, logarithm and finite probability transfer | `log_stability`, `finite_union_bound`, `failure_from_coordinate_tails` | Same logarithmic radius and finite probability union bound |
| Theorem 5, independent weighted loci | `weighted_centered_subgaussian`, `weighted_hoeffding`, `weighted_hoeffding_effective_loci`, `weighted_hoeffding_union`, `metal_correlation_hoeffding` | Actual independent bounded-variable concentration through Mathlib, with the literal JC factor `9/8`; common expected correlation is supplied by Theorem 2 and the same-law model |
| Theorem 5, transfer to topology | `log_stability`, `four_point_stability`, `nj_row_shift`, `nj_q_shift`, `nj_reduction_shift`, `pendant_shift_preserves_error` | Error and finite NJ algebra proved; inductive algorithm interpretation, Atteson safety theorem and algebra solving the failure threshold are explained in the paper |
| Corollary 6, fixed-GTR extension | Apply the scalar construction to each nonzero mode; `sum_modes_four_point` proves preservation of the common split by finite sums | The fixed reversible spectral representation and determinant product are external background; no matrix-valued stochastic model or log-det finite-sample bound is claimed |

The manuscript's end-to-end data bound is the composition of the displayed model, concentration, stability and standard reconstruction results. There is no declaration that asserts the correctness of the Python program or constructs an entire random labeled genealogy. This boundary is stated in the manuscript rather than hidden in an assumption called “additivity.”

## Quantitative constants

The bounded-rate theorem sets

\[
L=\frac{c_-}{c_-+2r_+},\quad U=\frac{c_+}{c_++2r_-},\quad
\rho=e^{-r_+D}L,\quad
\beta=\frac12\log\left(1+\frac{2r_-}{c_+}(1-e^{-c_-f})\right).
\]

`uniform_internal_lower` states the bound using this literal beta formula. `uniform_pair_lower` states the correlation lower bound using the literal exponential and path-duration envelope. `metal_correlation_hoeffding` uses `q̂ = 1 − (4/3)Σ aℓXℓ`, `q = 1 − (4/3)Σ aℓE[Xℓ]`, and exponent `−(9/8)η²m_eff`.

The paper applies these to `η = ρ(1 − exp(−β/4))`. A union bound over unordered taxon pairs gives failure at most `n(n−1)exp(−(9/8)η²m_eff)`. The required lower bound on `m_eff` follows by rearranging that displayed expression. The asymptotic order uses elementary limits with fixed envelopes and diameter; it is not a separate claim of optimal constants.

## Neighbor-joining detail

Atteson's all-edge safety-radius theorem is external. For an internal-edge-only application, the paper shifts each off-diagonal true and observed distance by `s_i+s_j`, choosing nonnegative shifts large enough to raise every true pendant length to the internal lower bound. This leaves each error unchanged.

The formal source derives the row shift from the full sum, then proves that the literal NJ criterion changes by the same `−2Σs` for every distinct pair. It also proves that the reduction gives the old taxon's shift `s_k` when the new cluster is assigned shift zero. Induction with deterministic consistent tie handling preserves all joining choices. Applying the classical safety theorem to the shifted distances therefore yields the same topology for the original distances. The draft does not rely on an assumed row-sum transformation.

## Submission-source identity

`lean/scripts/sync.py` constructs both independent submission modules from the library. It preserves all definitions, namespaces, open declarations and section binders. In Solution it preserves all proofs; in Challenge it replaces only theorem bodies by intentional placeholders. It selects 32 main declarations for Comparator and emits an axiom-audit script. The check mode verifies byte identity against regenerated sources.

The independent Solution does not import the Challenge. Both import only Mathlib, so a future Comparator run will compare independently elaborated declarations. The actual compiler, standard-axiom audit, Comparator and NanoDa checks remain deferred and no successful result is inferred from the textual synchronization check.

## External background and excluded extensions

| Background used | Source | Treatment |
| --- | --- | --- |
| MSC two-lineage marginal and conditional JC correlation | Dasarathy, Nowak and Roch (2015), DOI `10.1109/TCBB.2014.2361685` | Formula interpretation cited; closed-form recurrence is explicit in the formal definitions |
| Reversible spectral/log-det representation | Allman, Long and Rhodes (2019), DOI `10.1137/18M1194134` | Cited spectral bridge; new independent-rate scalar part is proved |
| Bounded-independent-variable concentration | Hoeffding (1963), DOI `10.1080/01621459.1963.10500830`; Mathlib `Probability/Moments/SubGaussian.lean` | A concrete Lean derivation is supplied using existing proved Mathlib results |
| NJ safety-radius theorem | Atteson (1999), DOI `10.1007/PL00008277` | Cited theorem, with the new application’s pendant-shift identities proved |
| Tree path and quartet interpretation | Standard additive-tree geometry | Explained in the paper; path/list and four-point algebra formalized |

The finite formal model does not include arbitrary continuous rate distributions, time-varying within-edge profiles, population-correlated environments, variable substitution eigenbases, genealogy-dependent locus sampling, or a data-driven optimal weighting theorem. These remain outside the manuscript's claims.
