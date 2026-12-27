# Formalization of subnetwork revision

[Paper](paper.pdf) · [TeX](paper.tex) · [Proof routes](paper_routes.tsv) · [Target order](../lean/scripts/targets.json)

The public statements use the namespace `SubnetworkRepairDraft`. The [Challenge](../lean/palomar/SubnetworkRepair/Challenge.lean) imports the definitions through [GallDefs](../lean/SubnetworkRepair/GallDefs.lean). The [Solution](../lean/palomar/SubnetworkRepair/Solution.lean) imports [SubnetworkRepair](../lean/SubnetworkRepair.lean) and applies the proofs in `SubnetworkRepairProof`. The comparison covers every top-level theorem of that proof library.

## General merger

[Model](../lean/SubnetworkRepair/Model.lean) defines the active difference set, real weight, error cost, vote positions and vote mass. [MergerDefs](../lean/SubnetworkRepair/MergerDefs.lean) specifies the guide, legal record alphabet, candidate restriction profile, events and support masks. The type of candidates contains admissible topologies without repeated events. The match test for a retained record includes any evidence tags used in determining support.

| Paper | Lean result | Argument |
| --- | --- | --- |
| Proposition 1 | [`binary_size`](../lean/SubnetworkRepair/Merger.lean), [`binary_bound`](../lean/SubnetworkRepair/Graph.lean) | Equate outgoing and incoming arc counts. A supplied injection into the input occurrence pool bounds reticulations. |
| Theorem 2 | [`finite_winner`, `retained_optimal`](../lean/SubnetworkRepair/Merger.lean) | Extend feasible sets to all matching records, minimize cost and maximize score among minimizers. |
| Lemma 3 | [`reserve_criterion`](../lean/SubnetworkRepair/Merger.lean) | Event evidence survives every attack exactly when it is too expensive to change or contains a forced record. |
| Theorem 4 | [`uniform_repair`](../lean/SubnetworkRepair/Merger.lean) | Uniform singleton recovery is equivalent to provenance survival and absence of a budget split for each distinct same-guide pair. |
| Proposition 5 | [`joint_provenance`, `joint_margin`](../lean/SubnetworkRepair/Joint.lean) | Encode upward closed acceptance by requirements to hit complements of rejected sets. |
| Lemma 6 | [`unit_budget_partition_criterion`](../lean/SubnetworkRepair/Main.lean) | Characterize unit splits by cardinality. |
| Theorem 7 | [`unit_robustness`](../lean/SubnetworkRepair/Unit.lean) | Minimize support and distance over erasures when event witnesses are mutable. |

The threshold compares all same-guide candidates for every possible truth. It remains sharp for any fixed score, even if distinct candidates tie on both criteria. The global score maximum over weight maximizers implies the conditional comparison in DIMPLE Definition 4. A supplied score is a real number in Lean. If an application optimizes continuous parameters, a maximizing parameter choice is a separate requirement.

## Trinet method

| Paper | Lean result | Argument |
| --- | --- | --- |
| Lemma 8 | [`trinet_disagreement_propagates`](../lean/SubnetworkRepair/Main.lean) | The enclosing record determines its projection. |
| Theorem 9 | [`exact_minimum_hamming`](../lean/SubnetworkRepair/Main.lean) | A separating triple bounds each distance and an exact witness attains the minimum. |
| Theorem 10 | [`exact_unit_ambiguity`](../lean/SubnetworkRepair/Unit.lean) | Erase positions on a minimizing pair, partition the surviving differences and mix the profiles. |
| Theorem 11 | [`weighted_ambiguity_criterion`](../lean/SubnetworkRepair/Main.lean), [`weighted_threshold`](../lean/SubnetworkRepair/Weights.lean) | Reduce ambiguity to a split on a covered triple. Take the finite minimum over partitions and triples. |
| Proposition 12 | [`subset_sum_formula`](../lean/SubnetworkRepair/Weights.lean) | Maximize the attainable light part to minimize the larger part. |
| Lemma 13 | [`unit_majority_after_erasures`, `weighted_majority_without_ambiguous_partition`](../lean/SubnetworkRepair/Main.lean) | Compare correct and erroneous vote mass. |
| Theorem 14 | [`weighted_majority_identifies_each_trinet`](../lean/SubnetworkRepair/Main.lean), [`local_repair`, `weighted_repair`](../lean/SubnetworkRepair/Weights.lean) | A strict majority is unique. The encoding hypothesis identifies the network and all its restrictions. |

In the generic distance and ambiguity statements, separation and existence of a witness pair are explicit hypotheses. Projection-based repair uses an exact projection on clean records and same-guide deck encoding. The voting results describe mathematical correctness independently of the implementation of deck reconstruction.

## Gall specialization

| Paper | Lean result | Argument |
| --- | --- | --- |
| Lemma 15 | [`gall_projection`, `gall_encoding`](../lean/SubnetworkRepair/Gall.lean) | Restrict predicates twice and identify the hybrid and the arm order from anchored triples. |
| Lemma 16 | [`gall_swap`](../lean/SubnetworkRepair/Gall.lean) | Construct admissible arm relations in opposite orders on a designated pair. Tree predicates agree and exactly the required records distinguish the order. |
| Theorem 17 | [`gall_distance`, `gall_uniform`, `gall_repair`](../lean/SubnetworkRepair/GallRepair.lean) | Instantiate sharpness, survival, uniqueness of the exact winner and equality of all records after voting. |

A gall is a hybrid label with a transitive irreflexive precedence relation on ordinary leaves. A Boolean colouring witnesses that distinct leaves are comparable exactly within each arm. The record has marker, order and rooted tree predicates restricted to selected arguments. The admissible hybrid set is arbitrary. The linear order on labels in the witness construction chooses the other arm's order. The event is witnessed by any matching record containing the hybrid and another label. The abstract record alphabet of `gallMerger` permits arbitrary predicate replacements. Ambiguity witnesses use only real candidate restrictions, so the same necessity applies with just legal gall observations.

The path interpretation of the gall predicates, general lowest-stable-ancestor transitivity and applications of external full-deck theorems are in the paper. Graph enumeration, event inference, likelihood optimization, Python implementations and timing costs lie outside the kernel proof. [Direct DAG checks](../checks/dags.py) compare predicate equality with labelled graph isomorphism on finite fixtures.

## Replay

From `lean/` run `lake build`, then `lake env lean -DwarningAsError=true scripts/Audit.lean`. The audit visits the library and Solution modules including private declarations, calls `collectAxioms`, checks for the designated targets and writes `.lake/route_deps.tsv`. [Verification](../VERIFICATION.md) describes the allowed axioms and the interface, metadata and Comparator checks.
