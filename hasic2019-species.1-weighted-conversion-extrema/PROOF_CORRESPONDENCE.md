# Exact paper / Lean correspondence

Pure mathematical definitions are in `lean/WeightedConversion/Defs.lean` and `ConeDefs.lean`. `History S` is a finite binary extended tree indexed by its actual species cell. `project` prunes losses and suppresses unary surviving nodes. `Pairing R` is a multiset dominated by both duplication and loss occurrence multisets, exactly encoding feasible same-cell occurrence matchings. Distinct taxa make species locations distinct as descendant subtrees. `Cone.OptionIso` explicitly permits unordered daughter swaps while preserving species-labelled leaf occurrences.

All names below are in namespace `WeightedConversion`; `Cone.` identifies its subnamespace.

| Paper | Formal declaration(s) | Concrete proof argument |
|---|---|---|
| Theorem 1: universal attained-optimum cone | `Cone.general_optimal_lca_iff` | Every valid species/gene input has an actual LCA-mapped `IsLeast` cost witness iff `d <= c`. Uses the finite-attainment theorem and the sharp family. |
| Theorem 1: equivalent domination formulation | `Cone.general_lca_weight_iff` | Every raw history admits an LCA-mapped competitor of no higher cost iff `d <= c`. The definition quantifies literal `LcaMapped`, not an assumed normal-form oracle. |
| Theorem 1: sharpness rigidity | `Cone.normal_doubled_no_losses` | Every normal doubled-tree history, including unordered projections, has no losses. Thus no LCA loss extension can evade the counterexample. |
| Theorem 2: Pareto normalization | `Cone.normalize` | Typed one-hole contexts, actual grafts of extinct histories at same-cell losses, explicit pairing drop/shift/pruning, and strong induction on duplication-cell mass. Simultaneously decreases `(D,L-C,C)`. |
| Theorem 2: weighted consequence | `Cone.weighted_normalization` | The exact identity `cost = d*D + l*(L-C) + (c-d)*C` has nonnegative coefficients. |
| Lemma 3: exact LCA criterion | `Cone.normal_iff_lca_mapped` | Both directions: daughter occupancy gives literal LCA minimality, and missing occupancy would place all observed labels in a proper daughter cell. |
| Lemma 4: finiteness | `Cone.normal_costs_finite` | Actual constructor budgets `D+1 <= n` in live normal histories and `L+n <= |S|(D+1)` for all histories bound integer event triples. |
| Lemma 4: attainment | `Cone.optimal_lca_exists` | Construct a valid raw history; normalize; take a minimum of its nonempty finite normal cost set; dominate every arbitrary competitor. No well-ordering of real costs is assumed. |
| Theorem 5: universal family lower bound | `Cone.optimal_lower_bound_iso` | Split `D=m` versus `D>=m+1`; then use copy conservation and the exact cost identity. |
| Theorem 5: attainment | `baseline_project`, `baseline_cost`, `reserve_project`, `reserve_cost` | Literal baseline and ancestral-reserve histories with explicit same-species pairing multisets. |
| Theorem 5: exact least value | `Cone.exact_optimum_unordered` | `IsLeast (GeneralCosts S S.doubled d l c) (min (m*d) (d+m*c))`, over all finite histories. |
| Lemma 6 | `forced_cherries`, `Cone.doubled_duplication_bound_iso` | Structural induction: a species split cannot join equal-species tips. |
| Lemma 7 | `Cone.minimum_duplications_no_losses_iso` | Full label coverage forces both daughter projections; a minimum duplication budget excludes hidden or surplus duplications. |
| Lemma 8 | `copy_conservation`, `Cone.unpaired_duplication_iso` | Constructor-level path conservation and cancellation of same-cell paired occurrences. |
| Corollary 9 | `strict_improvement_iff`, `Cone.every_discount_fails_unordered`, `Cone.uniform_lca_unordered_iff` | Exact threshold, finite caterpillar witness for every conversion discount, and uniform classification within all species shapes of the doubled family. |
| Corollary 10 | `Cone.positive_unbounded_gap_unordered`, `Cone.zero_conversion_optimum_unordered` | Exact substitutions for positive costs and for fixed zero conversion cost. |

## Primitive modules

`ConeBasic` proves constructor and context identities. `ConeGraft` recursively replaces a literal loss by an extinct subtree, including at an occurrence in a typed context. `ConePairing` proves legal pairing transport and cost domination from exact multiset identities. `ConeHidden` handles hidden duplications, including both self-pair cases. `ConeLower` handles paired/unpaired lowering and replacement of surplus duplications. `ConeNormalize` finds a lowest bad duplication and terminates by strictly decreasing mass. None assumes a biological rewrite relation or a normalization hypothesis.

`ConeModel` proves the two-way semantic LCA bridge. `ConeSharp` treats unordered doubled-family rigidity and the universal domination criterion. `ConeFinite` proves finite event budgets and the final universal attained-optimum iff. The base family modules are retained unchanged. `ConeFamily` adds direct unordered versions of mandatory duplication count, minimum-count rigidity, unpaired-event conservation, exact optimization and all threshold/ratio corollaries. It uses literal isomorphism invariants of copy/cherry counts and the species-aligned split projection; no history-reorientation assumption is introduced.

## Target and scope boundary

The 30 standalone Challenge/Solution signatures are generated directly from source declarations. Challenge imports only `ConeDefs`, which imports the pure base definitions. Solution imports the full library and applies each source theorem. The synchronization check is source equality, not kernel elaboration. All 13 original canonical-order targets are retained as specializations; the primary paper family declarations now use the same unordered `GeneralCosts` domain as the cone theorem.

The native-event LCA predicate includes canonical duplication/speciation classification and excludes hidden duplications. It permits every extinct speciation subtree, so it is a loss-extension class, not merely the minimum-loss LCA history. The paper explains its connection to the source's canonical LCA reconciliation and broader completion model. Arbitrary hidden histories remain in the competing global-cost set.

No efficient general completion recurrence, runtime bound for normalization, or Python refinement is a numbered/formal result. The separate remaining-work checkpoint does not supply assumptions to any proof. Library and Solution contain no intentional proof holes or custom axioms; this is a source-reviewed **uncompiled** draft.
