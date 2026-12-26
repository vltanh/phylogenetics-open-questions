# Manuscript–Lean correspondence

All declarations below are in namespace `LogDetAnomalies`. They are complete source drafts, not compiled certificates. The numbered paper statements use the same explicit pair-law model as the Lean definitions.

| Paper result | Declarations | Exact scope |
|---|---|---|
| Lemma 1, literal graph | `literal_network_edges`, `literal_network_display` | The actual seven edges, every vertex degree, decreasing vertex indices, root reachability, and rooted triples for both parental switchings. |
| Lemma 2, finite hazard calculation | `survival_bounds`, `hazard_mass`, `early_closed`, `early_bounds`, `stage_bounds` | Real interval integrals of the first-coalescence density, exact primitive, strict ordering and the rate × duration bound. |
| Lemma 3, physical coefficients | `root_bounds`, `physical_coefficients`, `physical_gain_bounds`, `physical_transforms_positive` | Constant-rate recurrence; positivity follows from integral bounds and routing weights, not from an anomaly assumption. |
| Lemma 3, observable distance | `jc_determinant`, `jc_logdet`, `jc_order_iff`, `network_anomaly_iff` | Literal 4×4 JC matrix, exact determinant, logDet normalization and contrast sign. JC pair marginal identification from mutation on an ultrametric genealogy is cited model background. |
| Theorem 4, exact phase | `routing_identity`, `square_decomposition`, `zone_exists_iff`, `correlation_threshold_iff`, `network_zone_exists_iff`, `network_common_inheritance`, `correlation_monotone` | A negative contrast exists iff the exact threshold holds; same for population logDet in the specified network pair law. The constructive witness is `q=√E₀/(√E₀+√E₁)`. |
| Theorem 5, full interval | `discriminant_positive`, `root_factorization`, `roots_inside`, `full_interval`, `interval_width`, `network_interval` | Exact two roots in `(0,1)`, complete negative set, and interval length. The elementary identification of interval length with conditional uniform probability is not a separate measure-theory formalization. |
| Theorem 6, quantitative finite rates | `uniform_contrast_bound`, `network_uniform_interval`, `arbitrary_conditional_coverage` | Uniform negative margin and an explicit positive-rate construction for every fixed clock, shared/root rates, `α<1`, and `ε∈(0,1/2)`. The statement provides the exact quantified interval conclusion; the supremum wording is its immediate numerical consequence. |

## Background model identifications

The Lean formalization starts from the standard two-lineage first-merger recurrence, not a newly constructed probability space of full random gene trees. The paper supplies the event-by-event derivation of that recurrence on the literal graph. The standard NMSC restriction/sampling-consistency fact is cited from Allman–Baños–Rhodes (2022), Section 2.2. The mixture model is explicitly defined: one common/independent choice per locus at the single hybrid; pair marginals then give the stated four routing outcomes.

The bounded-edge discounted densities are actual Lean interval integrals, and their closed forms and bounds are proved. The ancestral transform `exp(−sR) κ₀/(κ₀+s)` uses the standard Laplace transform of an exponential waiting time; the full infinite integral is not separately encoded. These are background process identifications, not assumed distance inequalities or hidden conclusions.

## What is not claimed

The package does not classify all network topologies; establish a prevalence distribution over times, rates and network shapes; treat every model of correlated inheritance; prove the same one-interval theorem for arbitrary GTR mixtures; or supply a calibrated finite-sample test. It is a partial answer to `rhodes2025.6`.

There is no claim of Lean kernel acceptance, executable axiom-audit success, Comparator/NanoDa acceptance, Palomar registration, peer review or source-author endorsement. The source audit is designed to expose statement mismatches before the later checking stage.
