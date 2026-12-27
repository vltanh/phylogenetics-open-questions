# Mathematical scope and proof map

[Manuscript](paper.pdf) · [TeX](paper.tex) · [Declaration table](theorem-map.tsv) · [Comparator](../lean/palomar/TemporalTraversal/comparator.json)

The comparison interface imports the definitions in `TemporalTraversal.BlockDefs`, `RouteDefs` and `Defs`. Public proof declarations in `TemporalTraversal.Proof` have the short names below. Each has a wrapper in `TemporalTraversalChallenge` in the Solution. The Challenge supplies only statements. The indexed and tail formulations describe the same first successor.

| Paper label | Target | Proved conclusion |
| --- | --- | --- |
| `lem:private` | `step_private` | Private witnesses persist and the width drops by one. |
| `thm:diameter` | `quadratic_route` | At most 22m(m+1) replacements within any fixed tier, for a private initial family of width m. |
| `cor:connected` | `fixed_tier_connected` | Reachability by fixed-tier moves. |
| `lem:first` | `first_step_connected` | Connectivity of the first successors by diamonds with an admissible common completion. |
| `thm:monotone` | `monotone_route` | At most 22m(m+1)+j−k moves to a higher tier j from k, each preserving the count or adding one. |
| `thm:lower` | `block_lower` | Two spines in the chosen tier force at least |w||z|/3 moves even when arbitrary tiers are allowed. |
| `thm:parent` | `bounded_parent` | A parent reaches the target from every valid chain in at most 22m(m+1) steps. |
| `cor:parent` | `convergent_route` | The parent induces eventual convergence on each tier. |
| `thm:profile` | `tree_reticulation_boundary` | The endpoints determine the first successor for a tree event followed by a reticulation. |
| `cor:component` | `profile_components` | Components of the tree, reticulation, tree profile on arbitrary private inputs coincide with first-successor classes. |
| `cor:four` | `four_label_indexed` | Component equivalence by list index on four labelled singleton inputs. |
| `cor:four` | `four_label_profile_components` | Component equivalence by the head of the tail on four labelled singleton inputs. |
| `lem:block` | `block_progress` | Decorated blocks preserve private witnesses and containment of historical clusters, drop width by one and create a fresh output. |
| `lem:order` | `unique_schedule` | Uniqueness of a greedy schedule among permutations of the same decorated events. |
| `thm:extend` | `schedule_extension` | Exact residual budgets for greedy schedules with a uniform cap and a decoration on every feasible support. |

## Semantics

A cluster is a finite label set, a family is a finite set of clusters, and a completion records the initial and terminal families. An event replaces distinct active clusters by their unions. A move differs at one interior rank. The library recovers event types from the removed clusters. `Path` bounds the number of moves in a tier. `Free` permits either endpoint to have any count. `Rising` allows a count increase by at most one. The block lower bound concerns a pair in the same tier and applies even to routes using `Free`.

The spine order supplies two arms, then the pivots, then the remaining tree inputs. `Sweeps`, `Adjacent`, `Shift` and `Slide` prove the exchanges and costs used by `Normalize`. `Potential` and `Duration` count visits of the designated original atoms at each rank. Balanced blocks give the stated asymptotic bound by arithmetic. `Parent` uses least route lengths to prove bounded convergence. The polynomial parent computed from intersecting paths is analyzed separately in the paper.

For the unranked generator, `Block` uses a pivot, a nonempty set of other arms and an integer decoration. The permission predicate selects encodings of unordered binary merge trees on those arms, or a fixed orientation on a tree pair. `Rich` requires a permitted choice for each feasible support. Keys encode the order of the input sets. The extension criterion works for any such permission predicate and any natural keys. The proof constructs a continuation consuming a cluster absent at earlier decisions. Uniqueness applies to executable greedy words on the same multiset of events.

## Boundary

The manuscript justifies the ranked correspondence using Moulton and Spillner and constructs the inverse of decorated contraction for the stated temporal class. These graph correspondences, existence of a least ready order for a topology, the cardinalities on four labels, the explicit parent table, reverse search and complexity estimates are outside the Lean statements. Python checks exercise the algorithms and identify unranked topologies from arcs and labelled leaves. They are independent of kernel verification.
