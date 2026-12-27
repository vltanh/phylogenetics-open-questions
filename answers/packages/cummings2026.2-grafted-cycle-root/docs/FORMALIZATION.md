# Proof correspondence

The [manuscript](paper.pdf) studies exact quintet CFs in the independent-inheritance network coalescent. The formal results use real-valued observables, finite panels and sets of binary edge addresses. The namespace of the library is `TransversalRooting`. Each compared name below is exported under `TransversalRootingChallenge` by [Solution](../lean/palomar/TransversalRooting/Solution.lean).

| Paper | Lean declarations | Inputs and conclusion |
| --- | --- | --- |
| Theorem 4 | `decode_B`, `decode_C`, `decode_AB`, `decode_BC`, `decode_CD`, `decode_orientation` | The sign and depth tests use the reduced rows. The sign of the first contrast selects the orientation together with the vanishing of the other contrast. In the positive rows the residual distinguishes the pendant and the cycle edges. |
| Lemma 5 | `balanced_panel_gap`, `panel_exists`, `observed_gap` | Balanced internal cuts fit in a panel containing zero. Any surviving half-open interval with no strictly interior panel point has size at most the rounded fifth. |
| Lemma 6 | `rounded_search` | An integer recurrence with a rounded contraction by a positive divisor gives the rounded power bound. |
| Proposition 7 | `adaptive_interval_bound`, `adaptive_lower` | The recurrence with divisor five bounds interval sizes. An injective map from candidate edges to padded reply words gives the information bound. |
| Proposition 8 | `covering_panels_identify_arc`, `fixed_lower` | Fixed hybrid and full coverage separate gaps. Omitting a vertex prevents distinction of its adjacent edges. Erasing the hybrid from each panel gives the capacity bound. |
| Lemma 9 | `incidence_unique` | On a connected graph, reports that strictly decrease distance to each candidate force equality if all neighbors of the first candidate report. |
| Lemma 10 | `attachment_minimizers_identify_split` | A nonempty constant maximum-depth set with a strict gap elsewhere is exactly the attenuation minimizer set. |
| Proposition 11 | `piece_unique` | A realized binary edge address equals the unique prefix whose terminals minimize the observations. Both child branches of proper prefixes must have terminal witnesses. |
| Lemma 12 | `direction_from_probes` | With strictly increasing depth on the root path, opposite child probes determine the branch of the root or the anchor direction. |
| Proposition 13 | `centroid_probes`, `centroid_bound` | A pair of terminal probes retains the true address in a set of at most the rounded half, for every active set of size greater than one. The rounded power bound applies to the resulting size recurrence. |
| Proposition 14 | `network_plan`, `network_budget` | Given correct directions at valid forks, a decision tree of bounded depth recovers every candidate. The leaf and port inequalities imply the linear edge bound. |

## Boundaries and representations

Theorem 1 assembles the results in the paper. Lemmas 2 and 3 supply the clean representatives and the projection law. The quartet result of Allman et al., the graph arguments for admissible root positions and the identification of retained ancestral paths with binary addresses are manuscript inputs. In particular the incidence graph and the terminal proxy map are supplied to the formal arguments. The Lean statements do not internally construct a stochastic network.

[Definitions](../lean/TransversalRooting/Defs.lean) gives the affine forms in Table 1 order starting at index one, the signed residual test and reversal of the output index. Theorem 4 in Lean starts from the reduced `Slice` equations displayed in its proof. The formal premises impose positivity and strict bounds where the algebra uses them. The [symbolic recurrence](../checks/kingman.py) checks the substitution of the CFs into those equations, including the cases with reversed label order. This executable derivation lies outside the kernel proofs.

The adaptive statement takes the contraction as input. The application uses the projection law and Lemma 5 to supply it. A stopping rule can extend a singleton interval constantly, or a pendant result by zero. The transcript premise follows because a deterministic distinguishing tree has prefix-free terminating words. The fixed-panel upper construction is the partition with padding in the paper.

[Piece definitions](../lean/TransversalRooting/PieceDefs.lean) represent a piece by terminal addresses with a branching condition. The empty address names the anchor edge. Only prefixes of the true edge need strictly increasing depths. The longest common prefix with a terminal gives the measured depth, taking the root depth itself at the true address. The centroid result lets the active set be arbitrary, without requiring prefix closure.

[RootPlan](../lean/TransversalRooting/PieceDefs.lean) indexes a plan by the permitted forks and its depth bound. [Centroid](../lean/TransversalRooting/Centroid.lean) constructs the plan recursively under a cardinality bound. Proposition 15 supplies the network reduction in the paper. It replaces the entering hybrid edges by separate leaves, realizes a direction by a cycle panel or a pair of pendant depths and counts the vertices. The [graph checks](../checks/networks.py) test that reduction against pruned gene quintet models for every admissible edge of the example networks.

## Local verification

The full library and Solution pass [the declaration audit](../lean/scripts/Audit.lean). The [signature check](../checks/sync_palomar.py) compares Challenge and Solution, target order and audit module coverage. The [paper routes](paper_routes.tsv) agree with the proof dependencies of the mapped results in `.lake/route_deps.tsv`. The placeholders in [Challenge](../lean/palomar/TransversalRooting/Challenge.lean) specify the comparison interface. The [metadata](../lean/palomar/TransversalRooting/formalization.yaml) records the independent kernel replay and statement order.
