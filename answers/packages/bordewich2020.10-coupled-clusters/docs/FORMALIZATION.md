# Proof map

The [numbered statements](paper.pdf) use the [shared definitions](../lean/CoupledClusters/Common.lean). The [Challenge](../lean/palomar/CoupledClusters/Challenge.lean) imports the shared graph, template and machine definitions. Each [Solution](../lean/palomar/CoupledClusters/Solution.lean) target in `CoupledClustersChallenge` uses the corresponding theorem of `CoupledClustersChallenge.Proof`. See the [theorem table](theorem-map.tsv), [proof references](paper_routes.tsv) and [verification commands](../VERIFICATION.md).

| Paper label | Module | Target | Mathematical statement |
| --- | --- | --- | --- |
| `lem:dom` | [Reductions](../lean/CoupledClusters/Reductions.lean) | `domination` | Deletion of dominated inputs preserves feasibility. |
| `lem:relax` | [Reductions](../lean/CoupledClusters/Reductions.lean) | `cluster_relaxation` | Every feasible profile passes the single-cluster test. |
| `lem:rank` | [Counting](../lean/CoupledClusters/Counting.lean) | `rank_eq_indegree_two` | Arc surplus counts the indegree-two vertices. |
| `lem:switch` | [Counting](../lean/CoupledClusters/Counting.lean) | `switching_count` | A rank bound caps the number of distinct switchings. |
| `thm:sweep` | [Normalize](../lean/CoupledClusters/Normalize.lean) | `normal_switching` | Removing empty clades and contracting equal clades gives a binary tree. |
| `thm:capacity` | [Capacity](../lean/CoupledClusters/Capacity.lean) | `clade_card` | Every switching has exactly the binary number of proper clades. |
| `lem:add` | [Reductions](../lean/CoupledClusters/Reductions.lean) | `width_add_requirements` | Adjoining requirement vertices costs at most their number in width. |
| `lem:forest` | [Forest](../lean/CoupledClusters/Forest.lean) | `network_width` | The network has treewidth at most its rank plus one. |
| `lem:copy` | [Width](../lean/CoupledClusters/Width.lean) | `width_copied` | Bag replication handles copies with shared leaves. |
| `thm:host` | [Host](../lean/CoupledClusters/Host.lean) | `host_bound` | A relaxation witness gives a marked host of bounded treewidth. |
| `thm:decode` | [Decode](../lean/CoupledClusters/Decode.lean) | `read_host` | Reading marked incidences preserves the displays of every network. |
| `thm:index` | [Search](../lean/CoupledClusters/Search.lean) | `index_exists` | A choice of bounded-width hosts exists on every feasible relaxation. |
| `thm:build` | [Regions](../lean/CoupledClusters/Regions.lean) | `build_iff` | A component cut condition is equivalent to displaying its local triples. |
| `thm:local` | [Template](../lean/CoupledClusters/Template.lean) | `template_iff` | Local compatibility is equivalent to realizing each cluster as a visible mass. |
| `thm:extract` | [Extract](../lean/CoupledClusters/Extract.lean) | `extract` | Cutting a displaying network gives a template of its exact rank. |
| `thm:clean` | [Shrink](../lean/CoupledClusters/Shrink.lean) | `cleanup` | Unary contraction preserves displays and never raises rank. |
| `thm:assemble` | [Assembly](../lean/CoupledClusters/Assembly.lean) | `assemble` | The donor template constructs a displaying binary network within its rank. |
| `thm:iff` | [Assembly](../lean/CoupledClusters/Assembly.lean) | `assembly_iff` | The whole-tree feasibility problem is equivalent to the finite template tests. |
| `lem:capof` | [Anchors](../lean/CoupledClusters/Anchors.lean) | `anchor_cap_of` | A clade bound implies the anchor cap. |
| `lem:switchof` | [Anchors](../lean/CoupledClusters/Anchors.lean) | `residual_common_switching_of` | A clade bound gives a common residual switching near capacity. |
| `thm:cap` | [Capacity](../lean/CoupledClusters/Capacity.lean) | `anchor_cap` | Feasibility bounds fully resolved inputs without a clade hypothesis. |
| `thm:share` | [Capacity](../lean/CoupledClusters/Capacity.lean) | `residual_common_switching` | Near saturation all residual rows fit in a common switching family. |
| `thm:pack` | [Pack](../lean/CoupledClusters/Pack.lean) | `packing` | Merging rows uncovered by anchors preserves every smaller feasible budget. |
| `thm:extend` | [Pack](../lean/CoupledClusters/Pack.lean) | `complete_row` | Completing a pivot branches over exactly its binary refinements. |
| `thm:fan` | [Fan](../lean/CoupledClusters/Fan.lean) | `options_bound` | The number of possible binary completions is bounded by the clade deficit. |
| `thm:branch` | [Pack](../lean/CoupledClusters/Pack.lean) | `advance_iff` | Under a binary-cover lower bound, completion and packing decide feasibility. |
| `thm:search` | [Search](../lean/CoupledClusters/Search.lean) | `search` | Every host search admits an answer and every accepted output is optimal. |
| `thm:joint` | [Machine](../lean/CoupledClusters/Machine.lean) | `fpt_couplings_of_run` | A compiled host search suffices for the joint parameter. |
| `thm:actual` | [Machine](../lean/CoupledClusters/Machine.lean) | `fpt_selected_width_of_run` | A compiled host search suffices for the selected-width parameter. |
| `thm:near` | [Machine](../lean/CoupledClusters/Machine.lean) | `fpt_anchors_of_run` | A compiled packing and host search suffices for the near-capacity promise. |

## Scope

[Defs](../lean/CoupledClusters/Defs.lean) defines finite rooted networks by their arcs, switchings by parent choice, profiles by laminar rows and templates by donors, home components and switching bits. [Common](../lean/CoupledClusters/Common.lean) defines the projection to a switching tree, component hierarchies, loose networks, packed profiles, completion options and the finite search and machine specifications.

The cut and assembly proofs connect local rooted triples to actual directed networks, including unary suppression and repeated donor components. The host bound uses the projection from network copies to tree copies and decodes demands back into entire rows. In `packing` the threshold uses the input budget `k`, while the test can use any `r ≤ k`. In `advance_iff` the pivot collection stays fixed as the current row set grows. The cover lower bound `forces` quantifies over binary covers, independently of the existence of a network.

The statements labelled `thm:joint`, `thm:actual` and `thm:near` assume `HostRun` or `PackedRun`. They express implications for the specified finite-control machine and bit encoding. The [manuscript](paper.tex) gives the algorithmic justification of these premises, the generation and branching costs and the rank-only application. The external cluster algorithm, the MSO translation and its execution, and the transfer from soft display of nonbinary trees to the row model lie outside the kernel proofs. See the [scope report](REPORT.md) for the boundary and the finite checks.
