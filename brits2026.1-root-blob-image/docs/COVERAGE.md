# Paper–Lean correspondence

The proof language is the paper's explicit finite Fourier-polynomial model.
`Main.lean` imports every module below. Complete proof scripts are supplied, but
Lean elaboration and kernel checking were not run. “Source-reviewed” is not a
claim of kernel verification.

## Definitions and model correspondence

| Canonical module | Mathematical object |
| --- | --- |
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
| --- | --- |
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
| Corollary 11: algebraic finite-path realization (graph application below) | `jc_path_lift` |

The quartet theorems allow arbitrary real competing pendant triples in the
necessity direction. Sufficiency preserves the target pendant channels. Thus
requiring physical family/rate constraints on both sets of pendants follows
whenever the target pendants satisfy them; no pendant-compensation gap remains.

## The general root-two-blob application

The formal generic result accepts actual finite weights and path lengths, with
positive weights summing to one and a natural upper bound on lengths. It computes
the mixture by finite sums. It does not assume an injectivity or reconstruction
conclusion, or an unspecified “effective map” as a hypothesis.

For an actual root two-blob with exactly two boundary edges, conditioning on its
finitely many reticulation choices gives the two-terminal path interface.
Sullivant's Proposition 5.6 supplies the standard attachment-marginal gluing
interpretation; the paper explains how keeping the exterior conditional law
unchanged transfers the exact local construction to the whole network.
This graph-to-path/gluing interpretation is a paper-level application of the
formal finite-sum result, not a formal theorem about arbitrary Lean graph objects.

The source's broader two-sub-blob terminology uses boundary vertices and can
include subgraphs of larger blobs. This package does not silently identify that
class with the two-boundary-edge class. General JC equality for the broader
class remains outside the result.

## Palomar integrity

There are **30** independent targets. `sync_targets.py` copies the five canonical
definition modules and exact theorem headers into the Challenge, which imports
only Mathlib. The Solution imports `RootBlobImage.Main` and supplies matching
proofs. The script checks byte equality with regenerated files.

Only the Challenge contains intentional target holes. The proof library and
Solution contain no `sorry`, `admit`, custom `axiom`, `unsafe`, or `native_decide`.
The supplied future audit checks the transitive dependencies of the 30 library
and 30 Solution declarations against `propext`, `Classical.choice`, `Quot.sound`.
That transitive audit, Comparator and NanoDa have not been executed.
