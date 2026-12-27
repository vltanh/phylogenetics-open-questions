# Correspondence between the manuscript and Lean

The [manuscript](paper.pdf) states the result for exact mixed-graph
restrictions. The Lean project treats the graph properties listed below
as interfaces. Its results concern finite graphs, records of restrictions,
adaptive strategies and traces of updates. The full identification of
each interface with an operation on a semi-directed network is in the
paper.

[Main](../lean/BlobReconstruction/Main.lean) records paper labels under
`BlobReconstructionResults`. The [Solution](../lean/palomar/BlobReconstruction/Solution.lean)
targets have the same names under `BlobReconstruction`. The
[definitions](../lean/BlobReconstruction/Defs.lean) and
[interfaces](../lean/BlobReconstruction/Inputs.lean) are shared with
Challenge. Proofs use the namespace `BlobReconstructionProof`.

| TeX label | Targets | Proof scope |
| --- | --- | --- |
| `lem:expose` | `cycle_intersection`, `excellent_paths`, `terminal_no_parallel` | [Cycle](../lean/BlobReconstruction/Cycle.lean) derives connectivity from edge coverage and the cut obstruction for a terminal with coincident parents. |
| `lem:augment` | `rank_closure`, `greedy_seed`, `core_seed` | [Augment](../lean/BlobReconstruction/Augment.lean) proves rank closure and the size and full rank of the greedy seed. |
| `lem:insert` | `suppress_inserted_leaf`, `local_growth` | [Basic](../lean/BlobReconstruction/Basic.lean) checks cancellation on mixed edge sets, including an arc entering a reticulation. Loss of total rank on deletion implies strict growth for each replaced rank. |
| `lem:guard` | `guard_rank` | The one remaining label detects a rank increase if each other individual extension stays below the old bound. |
| `lem:balance` | `tree_centroid`, `side_median`, `adaptive_halving`, `guarded_search` | [Search](../lean/BlobReconstruction/Search.lean) and [View](../lean/BlobReconstruction/View.lean) give a logarithmic-depth strategy from local probe outcomes. |
| `lem:tokens` | `edge_count`, `atom_count`, `update_step`, `update_cost` | [Charge](../lean/BlobReconstruction/Charge.lean) bounds live locations and the sum of rebuilt degrees. |
| `thm:main` | `total_cost`, `reconstruction_plan` | Greedy seeds and logarithmic strategies along an update trace have a joint bound on their scan, probe and exploration costs. |
| `thm:lower` | `transcript_count_bound`, `strategy_capacity`, `adaptive_lower` | [Basic](../lean/BlobReconstruction/Basic.lean) and [Lower](../lean/BlobReconstruction/Lower.lean) bound transcript capacity and output range and derive the factorial growth estimate. |
| `lem:enumeration` | `maximum_triple_is_crucial`, `distinguishing_query_uses_new_leaf`, `elimination_preserves_truth`, `adaptive_query_tree`, `piece_budget_bounds`, `sum_of_degree_powers` | The finite alternative for bounded views uses full-rank triple search, distinguishable-candidate elimination and explicit polynomial budgets. |

## Graph inputs

For a nontrivial simple piece, use its leaves as `U` and its excellent
cycles as the index type of `Exposure`. The rank of a subset is the total
reticulation count of its restriction, with value zero below two leaves.
Every internal edge belongs to an excellent cycle by Huber et al.,
Lemma 5.4. Applying `cycle_intersection` to the core supplies the connectivity
required in `Exposure`. Each cycle has a terminal at its sink. The predicate
`pinned D y` means that in the restriction on D, y is terminal or is the
unique marker keeping a parallel pair separated. Deleting y in either
case loses rank. The manuscript establishes the exposure rules for one
cycle, intersecting cycles and a marked parallel pair. It applies the
crucial-set theorem to obtain full rank once all requirements are met.
The cut argument in `terminal_no_parallel` treats adjacency in the region,
with explicit hypotheses on cuts and the number of possible neighbours.
It does not model every intermediate graph of a suppression sequence.

[PathDefs](../lean/BlobReconstruction/PathDefs.lean) records each directed leg by its targets and arcs. The increasing numbering in [Wedge](../lean/BlobReconstruction/Wedge.lean) ensures simplicity. In `excellent_paths`, take the root-to-source path, both arms ending at the sink and a root path to a different leaf that avoids the sink. The last contact of this path with the union gives disjoint legs whose up-down paths cover both arms. Extending to the pendant leaf, projecting to the mixed graph and analysing subsequent suppressions use the paper. The [exposure checks](../checks/exposure.py) construct directed rootings to test arm coverage and compare the reductions with direct mixed paths.

The trivalent star needs no cycle instance. Its entire leaf set is
available directly as a trinet. In a promoted piece the guards give
distinct boundary representatives. Only the incoming leaf can increase
the rank relative to the guarded triple. The paper establishes this
old-label hypothesis of `guard_rank` from nesting and the stem description.

## Search and costs

A location can permit several answers to a probe. In `guarded_search`
the given `allows` relation must admit a probe at each centre and chosen
key cut whose surviving locations are a singleton or empty, in one
branch, or on a strict side of one key cut. The key orders directions
and insertion gaps together. Directions carry all the atoms projecting
there. Flags such as the promotion location at the centre can have a
separate dummy key. A terminal answer can include identification of
the designated promoted vertex by the separately charged traversal.
The existence and graph cost of these probes are proved in the paper.
Lean picks the centroid and medians and constructs a decision tree
correct on every allowed oracle. One depth unit represents a bounded
group of exact queries, with the final traversal billed separately.

`Updates` stores degrees and ranks. Reordering allows the affected
pieces to be grouped together. An update preserves one old rank and
adds a port, creates a degree-three piece on a strong edge, or promotes
every transferred token to a strictly higher rank. The input degree
equation is the count of boundary edges of a connected subtree.
`update_cost` proves the reserve bound. With an empty initial list
and at most n leaf additions, `total_cost` proves the explicit upper bound
$u(1+\lceil\log_2(12n)\rceil)(3k+4)n$ under its aggregate cost hypothesis.
The factor u covers constant-size oracle procedures.

In `reconstruction_plan`, seed tasks have total degree at most the bill B, and there are at most R+B local searches for R updates. The proof combines `greedy_seed`, `guarded_search` and `update_cost`. Including the seed scans and departure along boundary directions, the resulting bound in groups of queries is $(k+2+\lceil\log_2(12n)\rceil)(3k+4)n$. The imported network structure supplies the local hypotheses and interprets each group as a bounded number of oracle calls. Correctness of
network gluing and polynomial simulation time are manuscript arguments.

The lower bound takes the labelled-tree cardinality and the answer
alphabet as inputs. The paper justifies them by edge insertion and
local numbering of answers. The randomized extension uses Markov's
inequality and averaging in the manuscript.

## Reproducibility

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The audit imports every library module and Solution, including private
and auxiliary declarations, and uses `collectAxioms`. Only `propext`,
`Classical.choice` and `Quot.sound` are permitted. Challenge placeholders
are isolated from Solution. The audit writes the statement labels and
dependencies to `.lake/route_deps.tsv`. From the package root,
`python3 -B checks/sync_palomar.py --check` compares Challenge, Solution,
the Comparator targets and the audit lists with Main. The proof map
and metadata use the labels in [paper.tex](paper.tex).
