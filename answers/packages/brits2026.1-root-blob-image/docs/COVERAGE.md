# Paper–Lean correspondence

The proof language is the paper's explicit finite Fourier-polynomial model.
`Main.lean` imports every module below.

## Definitions and model correspondence

| Canonical module | Mathematical object |
|---|---|
| `Defs.lean` | Channels, their four stochastic entries, strict eigenvalue bounds, JC/K2P/K3P equalities, the four literal retained-parent paths, mixture and quartet maps, rational lift |
| `GraphDefs.lean` | The concrete semi-directed diamond, permitted walks, undirected candidate root edges and reachability |
| `ContinuousDefs.lean` | The K2P rate inequality, its strict version, the second witness and rational rate-preserving lift |
| `SemidirectedDefs.lean` | One arbitrary actual core-edge channel, represented by the product of two bookkeeping factors; validity, family and rate conditions on the product only |
| `PathDefs.lean` | A literal normalized finite mixture of scalar JC paths, its contraction polynomial, explicit time and amplifier |

The graph certificate tests the seven undirected edges only. Internal directed
reticulation edges may also admit rootings; they are all inside the core, so this
does not affect root trapping or any image theorem.

The full semi-directed model does **not** assume its central channel factors into
two admissible physical edges. `center_is_arbitrary` represents any channel using
an identity sentinel. `network_depends_only_on_center` proves representation
independence. The stricter rooted refinement remains separately available.

The ordinary probability row is the explicit linear formula in `Defs.lean`.
Standard group-based Fourier inversion identifies the resulting tensor with the
ordinary leaf distribution. The ordinary-state checker independently reconstructs
that distribution by graph pruning, rather than using the effective edge.

The equivalence between finite-time K2P parameters and `x=z`, `x²≤y` is cited
classical model background. The Lean development proves the inequality-based
statements themselves; it does not formalize matrix logarithms or exponentials.

## Results

| Paper statement | Exact Lean counterpart |
|---|---|
| Lemma 1: root location and four-switching reduction | `root_reachability_iff`, `network_reduction`, `network_depends_only_on_center` |
| Lemma 2: two-step strict positivity | `mul_strict`, `kernel_sum`; `semi_effective_strict` applies it to the full network |
| Lemma 3: explicit stochastic lift | `lift_valid`, `lift_effective`, `lift_has_family` |
| Lemma 4: observable internal edge | `scalar_ratio`, `internal_unique` |
| Theorem 5: full stochastic diamond image | `semi_effective_image_iff`, `semi_quartet_image_iff`, `jc_all_realized` |
| Lemma 6: strict rate gap | `squareGap_mul`, `squareGap_blend`, `semi_path_cross_strict`, `semi_effective_rate_strict` |
| Lemma 7: explicit continuous-time lift | `continuous_is_strict`, `rateLift_valid`, `rateLift_compatible`, `rateLift_effective` |
| Theorem 8: full continuous-time K2P image | `semi_continuous_image_iff`, `semi_continuous_quartet_image_iff` |
| Corollary 9: both witnesses and nonfactorization | `boundary_admissible`, `boundary_not_product`, `semi_boundary_not_network`, `continuous_boundary_strict`, `continuous_boundary_valid`, `semi_continuous_boundary_not_network` |
| Lemma 10: general finite-path rational lift | `path_coefficient_gap`, `path_mixture_factor`, `path_lift` |
| Corollary 11: algebraic finite-path realization (graph application below) | `jc_path_lift`, `jc_marginal`, `jc_glue` |
| Theorem 12. K3P generators | `k3_rate_image_iff`, `k3_mixture`, `k3_lift_formula` |

The quartet theorems allow arbitrary real competing pendant triples in the
necessity direction. Sufficiency preserves the target pendant channels. Thus
requiring physical family/rate constraints on both sets of pendants follows
whenever the target pendants satisfy them; no pendant-compensation gap remains.

## Scope

Lean proves the diamond image criteria in Fourier coordinates, internal-edge recovery, the finite JC path lift and its effect on any exterior response. The generator dictionary, graph reduction for arbitrary regions and interpretation of exterior probabilities are manuscript arguments.

The stochastic diamond refutes universal equality for K2P and K3P. The JC argument allows connected exteriors under explicit rooting and single-edge suppression hypotheses. Counting boundary vertices alone permits a contraction of degree four. The paper gives an example and leaves more general suppression conventions open.

The independent statement modules copy the canonical definitions. The synchronizer regenerates these copies, the declarations and the wrappers.
