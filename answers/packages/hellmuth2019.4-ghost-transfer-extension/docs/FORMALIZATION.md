# Proof map

The [paper](paper.pdf) uses finite [gene trees](../lean/GhostTransfer/Defs.lean), [species networks and positions](../lean/GhostTransfer/Common.lean) and the [general host definition](../lean/GhostTransfer/ForkData.lean). The [Challenge](../lean/palomar/GhostTransfer/Challenge.lean) imports the definitions and the [grid family](../lean/GhostTransfer/GridData.lean). The [Solution](../lean/palomar/GhostTransfer/Solution.lean) uses the corresponding library proofs. The table gives short target names in `GhostTransferChallenge`. Full declaration names appear in the [theorem table](theorem-map.tsv).

| Paper label | Module | Target | Mathematical statement |
| --- | --- | --- | --- |
| `lem:leaf` | [Input](../lean/GhostTransfer/Input.lean) | `vertical_leaf` | Every gene vertex has a vertically descended gene leaf. |
| `lem:gene` | [Timing](../lean/GhostTransfer/Timing.lean) | `gene_edge_dated` | The gene dates strictly increase on every gene edge. |
| `lem:contemporary` | [General](../lean/GhostTransfer/General.lean) | `contemporary` | Every recipient arc is concurrent with and incomparable to the donor arc. |
| `lem:safe` | [General](../lean/GhostTransfer/General.lean) | `leaf_safe` | Leaf images, vertical order and transfer incomparability force leaf safety. |
| `lem:forkhost` | [ForkShape](../lean/GhostTransfer/ForkShape.lean) | `fork_standard` | The two hybrids per species give a simple planted network. |
| `lem:forkrank` | [ForkCount](../lean/GhostTransfer/ForkCount.lean) | `fork_count` | The paired hybrids give excess twice the gene leaf count plus the number of transfer vertices. |
| `lem:forksupport` | [ForkPaths](../lean/GhostTransfer/ForkPaths.lean) | `fork_exact_support` | The paired hybrid network preserves every vertical species set exactly. |
| `lem:forkcross` | [ForkTheory](../lean/GhostTransfer/ForkTheory.lean) | `fork_incomparable` | Leaf safety separates every transfer in the paired hybrid construction. |
| `lem:forkdated` | [ForkTheory](../lean/GhostTransfer/ForkTheory.lean) | `fork_dated` | The paired hybrid construction reconciles the full input and preserves strict vertical ancestry. |
| `thm:forks` | [ForkTheory](../lean/GhostTransfer/ForkTheory.lean) | `fork_construction` | Leaf safety gives a simple dated exact-support host with two hybrids per species. |
| `thm:general` | [General](../lean/GhostTransfer/General.lean) | `possible_iff` | The leaf obstruction characterizes existence without disjointness assumptions. |
| `lem:plan` | [Plan](../lean/GhostTransfer/Plan.lean) | `core_exists` | The upward and downward passes define the front and back of every vertex. |
| `lem:front` | [Trace](../lean/GhostTransfer/Trace.lean) | `support` | Each front represents the vertical support of its vertex. |
| `lem:retained` | [Trace](../lean/GhostTransfer/Trace.lean) | `diverse_kept` | A speciation with diverse support retains its own branch vertex. |
| `lem:spine` | [Spine](../lean/GhostTransfer/Spine.lean) | `sketch_exists` | The component roots can be assigned to gates with distinct attachment arcs. |
| `lem:simple` | [Validity](../lean/GhostTransfer/Validity.lean) | `regular` | The sketch gives a simple dated network with terminal hybrids. |
| `lem:rank` | [Validity](../lean/GhostTransfer/Validity.lean) | `rank_bound` | The sum of the source counts minus the species count gives the indegree excess. |
| `lem:pass` | [Lineage](../lean/GhostTransfer/Lineage.lean) | `ancestral` | Vertical descent allows equal images only on a shared arc. |
| `thm:exact` | [Display](../lean/GhostTransfer/Display.lean) | `exact_support` | The species below each projected image equal its vertical support. |
| `lem:apart` | [Display](../lean/GhostTransfer/Display.lean) | `separate` | Images of disjoint supports cannot be ordered. |
| `lem:across` | [Display](../lean/GhostTransfer/Display.lean) | `across` | Distinct component arcs separate even overlapping transfer supports. |
| `thm:dated` | [Display](../lean/GhostTransfer/Display.lean) | `dated` | Safety and diversity give a dated reconciliation with landing arcs. |
| `thm:construct` | [Criterion](../lean/GhostTransfer/Criterion.lean) | `simple_extension` | A sketch yields an exact-support simple host of excess at most the gene-copy surplus. |
| `lem:terminal` | [Criterion](../lean/GhostTransfer/Criterion.lean) | `two_species` | A branching vertex in a simple network with terminal hybrids reaches distinct species. |
| `lem:necessary` | [Criterion](../lean/GhostTransfer/Criterion.lean) | `need_diversity` | Exact support forces diversity at every speciation in a simple host with terminal hybrids. |
| `thm:criterion` | [Criterion](../lean/GhostTransfer/Criterion.lean) | `simple_iff` | A simple terminal host with exact supports exists exactly for safe and diverse inputs. |
| `lem:obsafe` | [Criterion](../lean/GhostTransfer/Criterion.lean) | `observed_safe` | Disjoint transfer supports imply safety at transferred leaves. |
| `lem:observed` | [Criterion](../lean/GhostTransfer/Criterion.lean) | `observed_diverse` | Disjoint child supports at each speciation imply diversity. |
| `cor:observed` | [Criterion](../lean/GhostTransfer/Criterion.lean) | `observed_simple` | Every observed HGT input has a simple dated host with exact supports. |
| `lem:cut` | [Last](../lean/GhostTransfer/Last.lean) | `cut_bound` | The number of outside predecessors of a single-species region is at most its excess plus one. |
| `lem:force` | [Witness](../lean/GhostTransfer/Witness.lean) | `force_sources` | Speciations meeting at a single shared species require distinct entrances to its region. |
| `thm:forced` | [Witness](../lean/GhostTransfer/Witness.lean) | `lower_bound` | Single-species regions give simultaneous bounds on rank and hybrid count. |
| `lem:sharp` | [Optimal](../lean/GhostTransfer/Optimal.lean) | `sharp_lower` | Diversity and saturation force at least one hybrid per repeated species and excess at least the copy surplus. |
| `thm:optimal` | [Optimal](../lean/GhostTransfer/Optimal.lean) | `optimal` | For safe, diverse, saturated inputs the sketch minimizes hybrid count and excess with exact support. |
| `thm:grid` | [Grid](../lean/GhostTransfer/Grid.lean) | `grid_sharp` | Disjoint grids of cherries require a hybrid per species and attain the copy surplus. |
| `lem:sum` | [Construction](../lean/GhostTransfer/Construction.lean) | `reticulation_exact` | Counting terminal occurrences gives the multiplicity excess. |
| `lem:hcount` | [Construction](../lean/GhostTransfer/Construction.lean) | `hybrid_bound` | Repeated species index at most one hybrid each. |
| `lem:graph` | [Degrees](../lean/GhostTransfer/Degrees.lean) | `network_valid` | The ghost construction satisfies all planted network axioms. |
| `lem:excess` | [Degrees](../lean/GhostTransfer/Degrees.lean) | `graph_reticulation_exact` | Ghost completion has excess equal to the copy surplus plus the number of transfers. |
| `lem:internal` | [Reconciliation](../lean/GhostTransfer/Reconciliation.lean) | `internal_path` | A host path between retained events follows vertical ancestry. |
| `lem:support` | [Reconciliation](../lean/GhostTransfer/Reconciliation.lean) | `tip_reachable_support` | A species reached from an internal event lies in its vertical support. |
| `lem:position` | [Reconciliation](../lean/GhostTransfer/Reconciliation.lean) | `original_to_place` | The original arrival arc leads to its event position. |
| `lem:vertical` | [Reconciliation](../lean/GhostTransfer/Reconciliation.lean) | `vertical_ancestry` | Vertical ancestry is strict in the ghost graph. |
| `lem:ghostexact` | [Reconciliation](../lean/GhostTransfer/Reconciliation.lean) | `ghost_support` | The species reachable from each ghost-completion position equal its vertical support. |
| `lem:split` | [Reconciliation](../lean/GhostTransfer/Reconciliation.lean) | `speciation_reconciliation` | Speciation events use distinct successor vertices. |
| `lem:cross` | [Reconciliation](../lean/GhostTransfer/Reconciliation.lean) | `transfer_incomparable` | The donor and recipient images are incomparable. |
| `lem:arc` | [Timing](../lean/GhostTransfer/Timing.lean) | `arc_dated` | Host dates strictly increase on every ghost construction arc. |
| `lem:inside` | [Timing](../lean/GhostTransfer/Timing.lean) | `event_inside` | Duplication and transfer dates lie strictly inside their assigned arcs. |
| `lem:landing` | [Timing](../lean/GhostTransfer/Timing.lean) | `transfer_landing_overlap` | The donor event date lies on both entering arcs. |
| `lem:reconcile` | [Timing](../lean/GhostTransfer/Timing.lean) | `reconciliation_valid` | The ghost assignment satisfies the dated reconciliation conditions. |
| `thm:ghost` | [Timing](../lean/GhostTransfer/Timing.lean) | `universal_extension` | The ghost completion supplies a dated network with strict ancestry. |

## Representation

- `Input` supplies a parent map with a self-parented root. The depth increases and the height decreases along every nonroot edge. These rankings exist for every finite rooted tree. For example, take depth to be distance from the root and height to be the maximum depth minus the current depth. Only leaves contribute species labels.
- `Host.Standard` describes an arbitrary simple host on a finite subset of an ambient type. `Host.Regular` requires every hybrid to point to a species leaf. Edges have both endpoints in the node set, and unused symbols have no incident edges. The order on `Locus` uses equality or a path from the first head to the second tail.
- `Possible` quantifies over the host, placement, dates and landing arcs. In `Realizable` the host has terminal hybrids and the placement has exact support. In both cases `Dated` requires landing arcs to lead to recipient images. `contemporary` deduces their incomparability with the donor arcs. The landing function is total, and its values matter only at the roots of transferred components.
- The lower bounds use only `Host.Endpoints` and `ExactSupport` on the competing graph. A point assigned to a gene vertex in the paper corresponds to `finish (μ v)` in Lean. Every vertex assignment can use vertex positions.
- The ghost construction uses `Arc` for separate arc identities and `PReach` for paths in the incidence subdivision. `original_to_place` gives the landing order, `transfer_landing_overlap` gives concurrent dates, and `ghost_support` gives exact support. The combined theorem `universal_extension` records the host, events, dates, hybrid bound and literal indegree excess.

The [proof references](paper_routes.tsv) describe dependencies between numbered results. The [verification commands](../VERIFICATION.md) compare these with the library dependencies using the [audit](../lean/scripts/Audit.lean). The [scope report](REPORT.md) relates the input and host conventions to the source question.
