# Proof map

[Challenge](../lean/palomar/CuttableEncoding/Challenge.lean) and
[Solution](../lean/palomar/CuttableEncoding/Solution.lean) use the
namespace `CuttableEncodingChallenge`. Each proof calls the theorem
of the same name in `CuttableEncodingProof`. The graph and observation
definitions are in `CuttableEncoding`.

## Graph conventions

[Defs](../lean/CuttableEncoding/Defs.lean) uses a symmetric, loopless
adjacency predicate. A walk records all its vertices, including both
ends. Its length in edges is one less than the list length.
`Shortest` gives an attaining walk and a lower bound for every walk.
`HasWeightedMetric` sums symmetric integer lengths on consecutive
pairs, positive on every edge. The matrix includes the diagonal.
`SameCore` is a vertex equivalence preserving adjacency in both
directions and fixing the specified labels.

For the collisions vertices and labels have finite initial segments
as types. `Binary` requires connectedness and gives degree one to label
images and degree three to every other vertex. `Bridge` removes an edge
in both directions before checking reachability. `Cuttable` tests
every cyclic injection with at least three vertices. It requires the
cycle to have room for the run and every vertex in the run to meet a
bridge. `DisplaysSplit` uses two disjoint simple paths on an ordered
injection of four labels. Joining them by a shortest connection
yields the corresponding quartet. Section 3 compares positive weights
and quartets on the same pair of graphs. Section 4 uses different
graphs with all lengths one. Its formal proof permits the vacuous
parameter zero as well.

For the covered reconstruction, `CoreBinary` marks distinct degree-two
vertices in the graph after deleting the leaves. For distinct leaves
their marker distance is their leaf distance minus two. Each leaf
reattaches to its own marker. A long run has at least $L$ edges and
its endpoints have one marked neighbor each. `ForestAdj` leaves deleted
interior vertices isolated. `ForestPromise` includes the all-marked
case. Otherwise the forest, triplet cover, eligible pairs in
two-terminal components and bracketing conditions apply to **both**
realizations at a common threshold.

## Results and routes

| Manuscript | Declaration | Argument and modules |
| --- | --- | --- |
| Lemma 1 | `eligible_distance_in_forest` | A shortest walk entering a deleted chain traverses it in full. Equality at the length threshold forces the excluded pair. [Tree](../lean/CuttableEncoding/Tree.lean), [Run](../lean/CuttableEncoding/Run.lean), [Eligible](../lean/CuttableEncoding/Eligible.lean). |
| Theorem 2 | `covered_core_encodes` | Seen pairs transfer through a cherry in both forests. Terminal distance vectors locate unmarked medians and retained marks. The bijection preserves all edges, including the restored chains. [Fork](../lean/CuttableEncoding/Fork.lean), [Cherry](../lean/CuttableEncoding/Cherry.lean), [Prune](../lean/CuttableEncoding/Prune.lean), [Complete](../lean/CuttableEncoding/Complete.lean), [Transport](../lean/CuttableEncoding/Transport.lean), [Survey](../lean/CuttableEncoding/Survey.lean), [Shadow](../lean/CuttableEncoding/Shadow.lean), [Core](../lean/CuttableEncoding/Core.lean). |
| Theorem 3 | `quartet_and_weighted_distance_collision` | A cycle must use a complete side. Chord substitutions preserve disjoint paths and base distances give integer weights. Leaf labels determine the hubs and hence the matching. [Wheel](../lean/CuttableEncoding/Wheel.lean), [ChainRun](../lean/CuttableEncoding/ChainRun.lean), [Cyclic](../lean/CuttableEncoding/Cyclic.lean), [Reroute](../lean/CuttableEncoding/Reroute.lean), [Heavy](../lean/CuttableEncoding/Heavy.lean), [Renaming](../lean/CuttableEncoding/Renaming.lean), [Collision](../lean/CuttableEncoding/Collision.lean). |
| Theorem 4 | `unit_distance_collision` | A greedy Latin array eliminates all surviving pairs of words. The prefix overlap supplies a strict detour bound. Geodesics avoid the differing central edges. [Tableau](../lean/CuttableEncoding/Tableau.lean), [Select](../lean/CuttableEncoding/Select.lean), [Mix](../lean/CuttableEncoding/Mix.lean), [Pack](../lean/CuttableEncoding/Pack.lean), [Layout](../lean/CuttableEncoding/Layout.lean), [Grove](../lean/CuttableEncoding/Grove.lean), [Links](../lean/CuttableEncoding/Links.lean), [Routes](../lean/CuttableEncoding/Routes.lean), [Trivalent](../lean/CuttableEncoding/Trivalent.lean), [Protected](../lean/CuttableEncoding/Protected.lean), [Distinct](../lean/CuttableEncoding/Distinct.lean), [Crossing](../lean/CuttableEncoding/Crossing.lean), [Threshold](../lean/CuttableEncoding/Threshold.lean), [Unit](../lean/CuttableEncoding/Unit.lean). |
| Theorem 5 | `skeleton_encoding` | Common exposure identifies each partition by exchanges in triples. Pendant and complementary parts supply the bridge lengths. [FrameDefs](../lean/CuttableEncoding/FrameDefs.lean), [Skeleton](../lean/CuttableEncoding/Skeleton.lean). |
| Lemma 6 | `open_pole_encoding` | Pair comparisons align through shared letters. Disjoint comparisons with no cross comparison use the relative sign from a local quartet. [OpenWord](../lean/CuttableEncoding/OpenWord.lean). |
| Theorem 7 | `kernel_alignment` | First visits to marked midpoints recover walk counts in the residual forest. Strict sides of a pair and the tree four-point inequality synchronize orientations. The pin metric extends over the forest. [KernelDefs](../lean/CuttableEncoding/KernelDefs.lean), [WalkData](../lean/CuttableEncoding/WalkData.lean), [FirstHit](../lean/CuttableEncoding/FirstHit.lean), [Decode](../lean/CuttableEncoding/Decode.lean), [Certificates](../lean/CuttableEncoding/Certificates.lean), [FourPoint](../lean/CuttableEncoding/FourPoint.lean), [Orientation](../lean/CuttableEncoding/Orientation.lean), [Synchronize](../lean/CuttableEncoding/Synchronize.lean), [Hull](../lean/CuttableEncoding/Hull.lean), [Alignment](../lean/CuttableEncoding/Alignment.lean). |
| Lemma 8 | `decorated_kernel_encoding` | Repeating an index reserves places for a comparable pair of letters that fixes the edge orientation. Each trace on that edge can be read with the pair. [CardDefs](../lean/CuttableEncoding/CardDefs.lean), [ClosedWord](../lean/CuttableEncoding/ClosedWord.lean). |
| Proposition 9 | `open_blob_encoding` | The induced action on side bits carries consecutive atoms, ends and empty branches to their counterparts, fixing the anchor. [PoleDefs](../lean/CuttableEncoding/PoleDefs.lean), [Poles](../lean/CuttableEncoding/Poles.lean), [Quarnet](../lean/CuttableEncoding/Quarnet.lean). |
| Proposition 9 | `closed_blob_encoding` | The pin match and pole map transport all incidences in the expansion over a nonempty kernel. [Quarnet](../lean/CuttableEncoding/Quarnet.lean). |
| Lemma 10 | `forest_transfer` | Matched pin rows detect the indices touching each component. A choice of one such index per contact set gives an injection of components into those of the reference forest. The edge balance forces acyclicity. [TransferDefs](../lean/CuttableEncoding/TransferDefs.lean), [Balance](../lean/CuttableEncoding/Balance.lean), [Contacts](../lean/CuttableEncoding/Contacts.lean), [Transfer](../lean/CuttableEncoding/Transfer.lean). |
| Theorem 11 | `normalized_quarnet_encoding` | Equal skeleton data give equal connecting edges. The local maps act independently on the disjoint sum of expanded blobs. [JoinDefs](../lean/CuttableEncoding/JoinDefs.lean), [Assembly](../lean/CuttableEncoding/Assembly.lean). |
| Theorem 11 | `smoothed_quarnet_encoding` | The isomorphism preserves the retained vertices and adjacency through a deleted midpoint. [ReductionDefs](../lean/CuttableEncoding/ReductionDefs.lean), [Suppress](../lean/CuttableEncoding/Suppress.lean). |
| Theorem 12 | `induced_quarnet_encoding` | Unit bridge lengths make common exposure sufficient for the skeleton comparisons. [Suppress](../lean/CuttableEncoding/Suppress.lean). |

## Normalized quarnet observations

Sections 5 and 6 of [the manuscript](paper.pdf) begin with all simple
binary four-leaf networks displayed as subdivisions on each four-element
label set. They select a greatest essential display, expose branch
positions by triples and reduce a branching blob at selected ports.
Suppressing port paths and folding parallel pairs gives either an open
word at a chosen anchor or a decorated simple cubic kernel. Section 8
explains assembly in terms of these choices. **The extraction of these
data from the raw graph deck is outside the Lean theorems.** The formal
input consists of the following relations.

- `Skeleton.Valid` imposes equivalence relations with exposing triples,
  unique centers of exposed triples and support conditions for lengths.
  `Skeleton.Cards` compares common exposure and lengths read at exposed
  positions. The proof derives equality of the branch partitions.
  `Skeleton.Unit` prescribes one bridge at each pendant and neighboring
  position. This is the hypothesis for the induced observation.
- `Poles` records depth, shared descents and a possibly absent relative
  order bit. `Poles.OpenCards` compares restrictions to triples up to
  reversal and compares relative signs at disjoint pairs without
  cross comparisons. The latter test uses Equation (3) in the paper.
  The cyclic case chooses the same port as anchor in both presentations.
- `Kernel.Regular` requires distinct pins at each index, an acyclic
  residual graph and at least two neighbors for each non-pin. Different
  indices may share a pin. `Kernel.whole` adds a midpoint for each
  indexed pair. In the application every kernel edge is subdivided.
  Anonymous midpoints on bare edges lie in the residual graph. This
  permits a local placement to send an unselected marked edge to a bare one.
- `Kernel.Attached` on the competing side requires distinct ends for
  each pair, at least two neighbors at each non-pin and a pin in each
  component. The proof derives acyclicity before using alignment.
- `Kernel.Reads` requires local isomorphisms with only the selected
  positions prescribed. A pair of equal requests can force the order
  of that pair of pins. `Poles.ClosedCards` uses a common assignment of
  letters to marked edges and gives placements and traces on four
  chosen letters, with repetitions permitted. The alignment conclusion
  yields a single forest isomorphism matching all pairs simultaneously.
- `Poles.expand` constructs actual graph vertices and adjacency from
  the tables. `PartCards` supplies common port indices and the
  corresponding local observation for graphs of this form. The
  implication works even for abstract tables satisfying the relations.
  It does not certify that a supplied table came from a binary network.
- `Assemble.combine` takes a common function assigning the connecting
  graph to a skeleton. A port in that graph denotes an actual vertex
  of its local expansion. Other vertices include leaves, junctions and
  intervening diamond vertices. `Smooth.graph` joins retained vertices
  that are adjacent or have a common deleted neighbor. In the intended
  expansion the unlabelled degree-two midpoints are pairwise
  nonadjacent, so this operation suppresses all of them.

The reduction of raw displays, the maximum display argument that
rules out hidden branches, the interpretation of recursive leaf deletion,
the literature comparison, running times, implementation and finite
examples are separate from the Lean arguments. The covered uniqueness
proof carries out the cherry transfer and the completion of terminal
distances internally.

## Verification

[Build and audit instructions](../lean/README.md) cover Lake,
`collectAxioms`, target synchronization, metadata and Comparator.
[The paper routes](paper_routes.tsv) list references in the proofs
of labelled statements. [The recorded difference](route_differences.tsv)
distinguishes reuse of a median argument from a dependency on the
covered-core uniqueness theorem. The declaration audit writes
`.lake/route_deps.tsv` in the Lean project by following proof terms
through helper declarations to the next labelled theorem. A paper
label can have separate declarations for its cases or conclusions.
