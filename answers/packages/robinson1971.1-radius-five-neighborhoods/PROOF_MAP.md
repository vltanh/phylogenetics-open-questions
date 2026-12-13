# Paper and Lean correspondence

The radius, ball and exact sphere results for split systems take a three-split small-scaffold condition as a hypothesis. The graph interpretation of compatible splits, cutting and gluing common scaffolds, completeness of the tree insertion procedure, shape orbits and Prüfer enumeration are paper arguments.

| Paper core | Lean targets | Exact boundary |
|---|---|---|
| Lemma 1, finite-set identity and excursion cost | `split_excursion_identity`, `outside_split_of_missing_common`, `common_split_excursion_cost`, `walk_split_budget` | Actual Finsets, compatibility/maximality and one-split walk bounds; no graph-tree oracle. |
| Theorem 2, compatible-split radius-five transport | `radius_five_preserving`, `radius_five_ball_transport`, `radius_five_sphere_transport`, `radius_five_sphere_sets` | Explicit local premise only for at most three differing splits; proves preserving walks and equality of balls/spheres without assuming global distances. |
| Theorem 3, concrete finite core tables | `universeN_insertion`, `universeN_count`, `universeN_nodup`, `coreI_rows_exact`, `coreI_certificate`, `coreI_full_change`, `coreI_shape_multiplicity`, `coreI_source_shape`, small `coreI_diameter_bound` | Literal leaf-insertion arrays, actual clade NNI replacement rows, full integer distance labels and histogram counts. Closed `decide` proof drafts; they have not been evaluated by Lean. |
| Certificate soundness used in Theorem 3 | `rows_give_distance_certificate`, `certificate_lower_bound`, `certificate_constructs_walk`, `certificate_exact_distance` | Constructs paths by descent and bounds every path using Lipschitz labels. |
| Theorem 4, weighted scaffold-fibre algebra | `cost_polynomial_product`, `component_cost_polynomial`, `scaffold_fiber_enumeration` | Lists retain actual target multiplicity; Cartesian choices sum local costs; polynomial products/sums are proved. |
| Theorem 5, profile and port arithmetic | `profiles_five_complete`, `profiles_five_count`, `consumed_excess_identity`, `scaffold_vertex_identity`, `port_polynomial_four` through `port_polynomial_eight` | All 19 excess-at-most-five profiles; exact local coefficient aggregation. `A3=1` is definitional. |

## Mathematical applications outside the formal conclusions

The manuscript labels these three applications explicitly as unformalized:

- **Actual-tree short geodesics.** The compatibility/maximality and one-change interfaces are classical split facts. The actual graph-tree small-scaffold path construction is proved in prose by cutting into 4–6-port components and gluing certified local paths. The library does not yet construct this model identification.
- **Source count and dynamic program.** The proof supplies the unique missing-source-edge decomposition and its inverse gluing construction, identifies the preserving graph with a Cartesian product, and proves the open-component DP invariant. The list-fibre generating algebra is formalized; the actual-tree bijection and Python dictionary refinement are not.
- **Unconditional chance probability.** The 19-profile list and exact port coefficients are formalized. The Prüfer degree-sequence count, free removal of temporary internal labels, and the resulting actual-tree ordered-pair interpretation are prose arguments. `pairPolynomial` defines the arithmetic formula; no theorem silently assumes that it already counts tree pairs.

## Finite graph interpretation

The core checker really checks neighbors computed by two clade replacements at each internal edge; it does not accept an abstract matrix of claimed distances. Source arrays equal `insertionTrees n`, are duplicate-free, have the expected sizes, and are classified by their concrete internal clade adjacency. Python independently checks a different recursive-bipartition universe and codimension-one-face graph.

Completeness of insertion as an abstract binary-tree universe and equivalence of the small shape classifications to label orbits are the explicit remaining model bridges. A complete formalization must discharge these; their status must not be described as merely a syntax-check boundary.

Challenge imports only definition/data modules, never proof modules. Solution imports the proof library. `lean/scripts/sync_targets.py` regenerates identical public statement headers and the Comparator target list. All 109 public theorem targets are included.
