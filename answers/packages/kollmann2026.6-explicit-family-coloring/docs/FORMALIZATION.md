# Formalization guide

The [paper](paper.pdf) uses [ExplicitCover.Defs](../lean/ExplicitCover/Defs.lean) for its shared objects. [Challenge](../lean/palomar/ExplicitCover/Challenge.lean) imports that module and states targets in `ExplicitCoverChallenge`. [Solution](../lean/palomar/ExplicitCover/Solution.lean) exports the same names with proofs in `ExplicitCover.Proof`. The library's [main interface](../lean/ExplicitCover/Main.lean) includes the ordinary tree and coloring results.

## Encoding and proof structure

* A `Tree` is a tip or fork. `T.labels.Nodup` enforces distinct natural-number labels. Binary paths identify forks, with `false` for left and `true` for right. `Minimal` means effective reduction, and `CPS` checks the pair coordinates. [Weave](../lean/ExplicitCover/Weave.lean) decomposes an effective row at its final cross pick. [Restriction](../lean/ExplicitCover/Restriction.lean) replays that shuffle on a restriction.
* `Tree.profile` gives partial assignments in ordinary or survival mode. `Covers` tests target replay and optional agreement. `Requests` indexes the targets by a finite set, while `Coverable` uses distinct ordinary leaf sets. `Coloring` uses natural numbers strictly below the budget on listed vertices. A zero budget therefore handles just the empty list.
* [PairMode](../lean/ExplicitCover/PairMode.lean) identifies when child winners realize a crossing pair. `Pairs.Slots` combines the crossing bounds with an injection into label and rank slots. [MatchRows](../lean/ExplicitCover/MatchRows.lean) leaves low slots unused and [FromMatch](../lean/ExplicitCover/FromMatch.lean) converts a matching to rows with enough winners. [Arrange](../lean/ExplicitCover/Arrange.lean) permutes child rows by the prescribed labels. `Pairs.table` is a predicate on survivor vectors. [Table](../lean/ExplicitCover/Table.lean) proves its invariant for fixed global winners. The pair theorems assume size exactly two. The manuscript gives the direct handling of singleton requests.
* [Boundary](../lean/ExplicitCover/Boundary.lean) masks a child winner outside its boundary, propagates the root marks, bounds the live labels and crossing requests by the budget and proves a common permutation law. [Reserve](../lean/ExplicitCover/Reserve.lean) assigns the required wins to final winners by permutations within label classes. The local capacity calculation is over rational numbers. The integral assignment theorem uses the finite version of Hall's theorem in Mathlib.
* `Stars.blocks` terminates in label zero and `Stars.path` assigns a length-three path to one undirected edge. [PathUpper](../lean/ExplicitCover/PathUpper.lean) constructs survivor rows from a vertex cover. [PathLower](../lean/ExplicitCover/PathLower.lean) charges selected interior vertices to individual edges and converts the remaining budget to a vertex cover.
* `ValidGraph` lists a simple graph by distinct ordered edges with the smaller endpoint first. Both graph embeddings permit isolated vertices. `perfectFrom` pads to a power of two. `darts` adds reversed edges and `meets` tests whether a head equals a tail. The color threshold is `middle k = Nat.choose k (k / 2)`. `tripleTree` uses one comb position per vertex, whereas `combTarget` uses one position per edge.
* `Raw.Network` stores a root and a finite arc set. `Rooted` requires a source reaching the whole acyclic graph. `General` specifies arbitrary-degree effective CPS rows under deterministic replay with optional TCS and per-index survival. `cut` permits reticulation indegree at least two. `play` contracts the greatest eligible unary vertex until stable on rooted inputs. The Boolean `verify` and `search` can be evaluated directly. [General](../lean/ExplicitCover/General.lean) proves strict arc decrease and shows that the live-step test enforces effectiveness.
* `Entries` uses binary `pick`, which tests indegree exactly two and suppresses the unary root first. [RawSplice](../lean/ExplicitCover/RawSplice.lean) proves the suppression diamond property. [VerifyRun](../lean/ExplicitCover/VerifyRun.lean) proves agreement of deterministic and binary replay under binarity. `TreeChild`, `Normal`, `reticulations` and `Subnetwork` in the structural results refer to binary graphs. Their exact-degree tests are independent of the arbitrary-degree verifier.
* A `Display` is the stable suppression of a named part. [RawPrune](../lean/ExplicitCover/RawPrune.lean) completes the part to a partial switching. `Subnetwork` allows leaf-preserving isomorphism after tracing and suppression. `Represents` gives the graph of a binary tree, and `Decorates` asks for both a named display and representation of its restriction. [Simulate](../lean/ExplicitCover/Simulate.lean) and [Reduction](../lean/ExplicitCover/Reduction.lean) transfer row and target replay.
* `B.Link x H` allows only the attachment name as an overlap, and `B.fill x H` substitutes the lower network at that leaf. [RawFactor](../lean/ExplicitCover/RawFactor.lean) extracts and recombines component rows. [RawTransfer](../lean/ExplicitCover/RawTransfer.lean) proves that retaining a nontrivial upper graph requires the lower winner. Theorems `graft` and `inside` assume an admissible upper row for the selected flag. [Diamond](../lean/ExplicitCover/Diamond.lean) supplies one on a normal upper network and permits fresh names.

## Scope

The verified reductions give exact yes-instance equivalences for the stated budgets. In particular `normal_cases` exhibits actual binary subnetworks and supplies both the ordinary tree-target equivalence and the mixed retained-network equivalence. Histogram enumeration, running times, published hardness inputs, the clique join, assembly and analysis of the fractional loss program, global rank allocation, approximation consequences and the random matching construction are in the manuscript. The Python implementations are independent tests. The general network decision procedure takes explicit graphs. It does not enumerate an implicit family or test a promise of subnetwork membership.

## Proof map

For each [TeX label](paper.tex) the table gives the short target name, module and assertion. The [reference snapshot](paper_routes.tsv) records numbered references inside proofs. [Verification](../VERIFICATION.md) derives their counterparts from Lean proof terms.

| TeX label | Target | Proof module | Assertion |
| --- | --- | --- | --- |
| `lem:shortest` | `shortest` | [Sequences](../lean/ExplicitCover/Sequences.lean) | Shortest reductions |
| `lem:canonical` | `canonical_profile` | [Profiles](../lean/ExplicitCover/Profiles.lean) | Canonical rows |
| `lem:profile` | `minimal_profile` | [Profiles](../lean/ExplicitCover/Profiles.lean) | Interleaved rows |
| `thm:mixed` | `mixed_requests` | [Color](../lean/ExplicitCover/Color.lean) | Mixed requests |
| `thm:color` | `coverable_iff_colorable` | [Color](../lean/ExplicitCover/Color.lean) | Ordinary restrictions |
| `thm:two` | `sparse_cover` | [Sparse](../lean/ExplicitCover/Sparse.lean) | Budget two |
| `lem:sparse` | `two_coloring_sparsification` | [Sparse](../lean/ExplicitCover/Sparse.lean) | Sparsification |
| `thm:pairs` | `pair_matching` | [Matching](../lean/ExplicitCover/Matching.lean) | Matching losses to slots |
| `lem:states` | `table_states` | [PairBudget](../lean/ExplicitCover/PairBudget.lean) | State domain |
| `thm:states` | `table` | [PairBudget](../lean/ExplicitCover/PairBudget.lean) | Winner vectors |
| `thm:compact` | `boundary_table` | [Boundary](../lean/ExplicitCover/Boundary.lean) | Feasibility with masked winners and marks |
| `lem:permute` | `permute` | [Boundary](../lean/ExplicitCover/Boundary.lean) | Permutations of marked rows |
| `thm:reserve` | `reserve` | [Reserve](../lean/ExplicitCover/Reserve.lean) | Align designated wins within label classes |
| `lem:double` | `double` | [Reserve](../lean/ExplicitCover/Reserve.lean) | Free losses and survivor use after doubling |
| `lem:integral` | `integral` | [Reserve](../lean/ExplicitCover/Reserve.lean) | Fractional assignment implies matching |
| `lem:fan` | `fan` | [Stars](../lean/ExplicitCover/Stars.lean) | One survivor |
| `lem:subdivision` | `subdivided` | [SurvivalPairs](../lean/ExplicitCover/SurvivalPairs.lean) | Subdivided edges |
| `thm:survivalpairs` | `survival_pairs` | [SurvivalPairs](../lean/ExplicitCover/SurvivalPairs.lean) | Survival and vertex cover |
| `lem:reference` | `references` | [Embeddings](../lean/ExplicitCover/Embeddings.lean) | Reference sizes |
| `lem:combsize` | `comb_target_size` | [Embeddings](../lean/ExplicitCover/Embeddings.lean) | Comb requests |
| `thm:comb` | `comb_graph_reduction` | [Embeddings](../lean/ExplicitCover/Embeddings.lean) | Comb embedding |
| `lem:perfectsize` | `perfect_target` | [Embeddings](../lean/ExplicitCover/Embeddings.lean) | Perfect requests |
| `thm:balanced` | `perfect_graph_reduction` | [Embeddings](../lean/ExplicitCover/Embeddings.lean) | Perfect embedding |
| `lem:chains` | `chain_labels` | [Middle](../lean/ExplicitCover/Middle.lean) | Chain labels |
| `lem:middle` | `middle_sets` | [Middle](../lean/ExplicitCover/Middle.lean) | Middle sets |
| `thm:arcs` | `dart_color` | [Darts](../lean/ExplicitCover/Darts.lean) | Arc coloring |
| `lem:three` | `middle_lower` | [Darts](../lean/ExplicitCover/Darts.lean) | Threshold |
| `lem:triplesize` | `triple_size` | [Triples](../lean/ExplicitCover/Triples.lean) | Triple sizes |
| `thm:triplemodes` | `triple_modes` | [Triples](../lean/ExplicitCover/Triples.lean) | Darts as requests |
| `thm:triple` | `triple_reduction` | [Triples](../lean/ExplicitCover/Triples.lean) | Ordinary triples |
| `cor:budget` | `three` | [Triples](../lean/ExplicitCover/Triples.lean) | Budget three |
| `lem:limit` | `certificate` | [Listed](../lean/ExplicitCover/Listed.lean) | Binary certificate |
| `thm:catalogue` | `entry_search` | [Listed](../lean/ExplicitCover/Listed.lean) | Binary candidate sets |
| `lem:check` | `verify` | [Search](../lean/ExplicitCover/Search.lean) | Binary verification |
| `thm:execute` | `search` | [Search](../lean/ExplicitCover/Search.lean) | Binary execution |
| `lem:normalize` | `play` | [GeneralSearch](../lean/ExplicitCover/GeneralSearch.lean) | Normalization after a pick |
| `lem:wide` | `general_certificate` | [GeneralSearch](../lean/ExplicitCover/GeneralSearch.lean) | Bounded certificates |
| `lem:wideverify` | `general_verify` | [GeneralSearch](../lean/ExplicitCover/GeneralSearch.lean) | Verifier at arbitrary degrees |
| `thm:widesearch` | `general_search` | [GeneralSearch](../lean/ExplicitCover/GeneralSearch.lean) | Explicit network search |
| `cor:models` | `specialize` | [GeneralSearch](../lean/ExplicitCover/GeneralSearch.lean) | Agreement of models |
| `lem:drawing` | `drawing` | [Graft](../lean/ExplicitCover/Graft.lean) | Named representations |
| `lem:graphrows` | `graph_rows` | [Graft](../lean/ExplicitCover/Graft.lean) | Replay on tree graphs |
| `thm:graphtree` | `graph_tree` | [Graft](../lean/ExplicitCover/Graft.lean) | Budget transfer |
| `thm:graft` | `graft` | [Graft](../lean/ExplicitCover/Graft.lean) | Keeping the upper graph |
| `thm:inside` | `inside` | [Graft](../lean/ExplicitCover/Graft.lean) | Targets below the attachment |
| `lem:classes` | `classes` | [Hybrid](../lean/ExplicitCover/Hybrid.lean) | Network classes |
| `thm:network` | `network` | [Hybrid](../lean/ExplicitCover/Hybrid.lean) | Embedding under a binary network |
| `lem:diamond` | `diamond` | [NetworkCases](../lean/ExplicitCover/NetworkCases.lean) | Normal upper graph |
| `cor:normal` | `normal_cases` | [NetworkCases](../lean/ExplicitCover/NetworkCases.lean) | Normal instances |
