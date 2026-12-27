# Proof map

[The manuscript](paper.pdf) studies label-preserving **vertex**
isomorphisms of finite mixed networks. It follows the single-source
multigraph convention of Linz and Wicke and addresses the performance
question in [van Iersel et al., Section 4.2](https://arxiv.org/pdf/2608.12430#page=23).

## Reading the definitions

The [library](../lean/BlobIsomorphism) uses the namespace
`BlobIsomorphism` for the objects and `BlobIsomorphismProof` for their
proofs. An `Iso` is an equivalence of vertex types preserving labels and
an ordered multiplicity table. An entry stores undirected multiplicity
and outgoing arc multiplicity. The transposed entry supplies incoming
arcs. A loop has a single table entry and contributes two incidences to
degree. Equal parallel occurrences do not have separate bijections.

`Input` in [PartnerDefs](../lean/BlobIsomorphism/PartnerDefs.lean)
records label uniqueness, reference label zero, degree conditions and
a witness `Partner`. Removing the stem and initial split of a rooted
binary network supplies its children, the remaining arcs and their
topological order. The child, parent and second-parent laws and the
suppression equation express the properties used in the proof. A
coincident pair of root children permits the loop. The theorem applies
to any table satisfying these laws. It does not decide rootability.

`Proper` in [Defs](../lean/BlobIsomorphism/Defs.lean) describes the
connected labelled graphs with a common vertex in every taxon-free
bridge side away from the reference label. `Binary` adds the degree and
bridge conditions. The implication from `Input` to `Binary` is
`partner_laws`. The position index is the union of the images of the
input vertices. The finite index proof permits any finite-type
enumeration in the count theorems. Missing positions have empty vertex
types. A marked colour includes the entire set of incident signed
bridge keys, even for a singleton at several bridges.

`HasRank` in [ShapeDefs](../lean/BlobIsomorphism/ShapeDefs.lean) uses
the equation $\#\text{incidences}+2=2\#\text{vertices}+2r$.
Each occurrence contributes one incidence at each endpoint. This is
the half-edge form of the cycle-rank identity for a connected blob.
The decision and count equivalences do not require a rank certificate.

## Results

| Manuscript | Library | Statements and proof |
| --- | --- | --- |
| Lemma 1 | [Partner](../lean/BlobIsomorphism/Partner.lean) | A minimum topological number finds an entering occurrence. A maximum gives an exit from a taxon-free side. These give `cut_undirected`, `common_pole` and `partner_laws`. |
| Lemma 2 | [Cuts](../lean/BlobIsomorphism/Cuts.lean), [Align](../lean/BlobIsomorphism/Align.lean), [Core](../lean/BlobIsomorphism/Core.lean), [Comparison](../lean/BlobIsomorphism/Comparison.lean) | `nested_bridges` and `bridge_key_unique` imply uniqueness of signed pins. `alignment` transports them along any input isomorphism. `marked_locked` and `positions_finite` establish marker rigidity and finite support. |
| Theorem 3 | [Glue](../lean/BlobIsomorphism/Glue.lean), [Main](../lean/BlobIsomorphism/Main.lean) | `blobEquiv` assembles the global bijection. Cross-blob entries follow from opposite pins on the same bridge, including preservation of missing entries by reversal. `graph_correspondence` and `graph_count` apply this bijection and `glue_count`. |
| Lemma 4 | [Geometry](../lean/BlobIsomorphism/Geometry.lean), [Rank](../lean/BlobIsomorphism/Rank.lean) | `blob_connected` and `blob_min_degree` enlarge a subset by the exterior branches at its vertices. |
| Lemma 5 | [Core](../lean/BlobIsomorphism/Core.lean) | `core_bijection` and `core_count` compare the fixed table and extend the remaining map. `all_locked` gives uniqueness for a fully marked target. |
| Lemma 6 | [Main](../lean/BlobIsomorphism/Main.lean), [Valence](../lean/BlobIsomorphism/Valence.lean), [Rank](../lean/BlobIsomorphism/Rank.lean) | `core_size` is the arithmetic implication. `blob_core_size` obtains the degree sum from actual incidences, including loops. |
| Lemma 7 | [Encode](../lean/BlobIsomorphism/Encode.lean) | `painted_bijection` lifts every map uniquely to dart pairs and recovers both endpoints in reverse. `simple_reduction` incorporates the fixed table test. |
| Lemma 8 | [Size](../lean/BlobIsomorphism/Size.lean), [Rank](../lean/BlobIsomorphism/Rank.lean) | `encoded_simple`, `encoded_size`, `encoded_degree` and `core_trivalent` give the support bounds. `blob_simple_bound` applies the rank calculation. |
| Theorem 9 | [Encode](../lean/BlobIsomorphism/Encode.lean), [Comparison](../lean/BlobIsomorphism/Comparison.lean) | `network_reduction`, `network_count`, `input_decision` and `input_count` give existence and the exact product on the respective graph classes. |
| Theorem 10 | [Orbit](../lean/BlobIsomorphism/Orbit.lean), [Rank](../lean/BlobIsomorphism/Rank.lean), [Comparison](../lean/BlobIsomorphism/Comparison.lean) | `orbit_step` factors a stabiliser by an image choice. `symmetry_power` uses decreasing undiscovered sets. `fibre_count`, `blob_symmetry` and `count_exponent` give the network bound. |
| Lemmas 11 and 12 | [Main](../lean/BlobIsomorphism/Main.lean) | `disjoint_least_ports` compares minima. `reverse_signs_involution`, `cycle_count_bound` and `core_search_bound` concern reversal and cardinality bounds for injective traversal records. |
| Theorem 13 | [PairDefs](../lean/BlobIsomorphism/PairDefs.lean), [Pairs](../lean/BlobIsomorphism/Pairs.lean) | `matrix_constraints` and `ties_characterize` describe the binary translations fixing the local matrices. Given a solution and indices for the equivalence classes of `Tie`, `pair_count` proves the formula by an explicit bijection. |
| Theorem 14 | [Pairs](../lean/BlobIsomorphism/Pairs.lean) | `exposed_cell` uses the degree budget to prove the drop when both orientations are possible. `tree_budget` bounds each search satisfying the drop conditions in `SearchCost`. |

The [route table](paper_routes.tsv) records citations in the numbered
proofs. The [dependency note](route_differences.tsv) separates the
search recurrence from the count at terminal nodes. The declaration audit writes `.lake/route_deps.tsv` from the
actual proof constants. The library and Solution use only the permitted
axioms `propext`, `Classical.choice` and `Quot.sound`. The
[Challenge](../lean/palomar/BlobIsomorphism/Challenge.lean) imports
the definitions and uses placeholders for the comparison targets.

## Verification boundary

The Lean proof concerns the mathematical comparison and cardinalities.
The depth-first bridge finder, integer sorting, direct traversal
implementation, uncoloured conversion, cost models, external algorithms
and timing experiments are outside the kernel proof. In particular the
trivalent decision bound from [Galil et al.](https://doi.org/10.1145/28869.28870)
is an application of a published algorithm. The measured BLISS solver
does not inherit that worst-case guarantee. The executable uses the
ordered bridge tree as a sparse representation of positions and omits
zero entries from the fixed table and boundary colours.

The [pair solver](../pair_count.py) represents cells by one or two slots.
A singleton repeats its slot with a pinned orientation. The paper justifies
the representation, sparse refinement, the existence of an exposed pair,
the partition of maps across branches and the linear cost per node.
Lean takes the matrices and pins as input, uses a reference solution for
the homogeneous equations, and takes the component indexing and search
recurrence as hypotheses. The [tests](../checks/pairs.py) exercise
consistent and contradictory cycles and compare branching computations
with whole-network permutations.

From `lean/`, run `lake build`, then
`lake env lean -DwarningAsError=true scripts/Audit.lean`.
The audit imports every library and Solution module, including private
declarations. Run `python3 -B scripts/sync_targets.py --check` for the
comparison set and `python3 -B scripts/update_metadata.py --check` for
the alignment. With local Lean export and Comparator executables
available, run `python3 -B ../checks/comparator.py` on a trusted build.
