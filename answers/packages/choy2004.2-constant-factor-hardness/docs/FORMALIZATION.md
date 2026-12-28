# Proof map

The [numbered statements](paper.pdf) use the [shared definitions](../lean/MasnHardness/Common.lean). The [Challenge](../lean/palomar/MasnHardness/Challenge.lean) imports the definitions and graph validators. Each [Solution](../lean/palomar/MasnHardness/Solution.lean) target in `MasnHardnessChallenge` uses the corresponding theorem of `MasnHardnessChallenge.Proof`. See the [theorem table](theorem-map.tsv), [proof references](paper_routes.tsv) and [verification commands](../VERIFICATION.md).

| Paper label | Module | Target | Mathematical statement |
| --- | --- | --- | --- |
| `lem:equiv` | [Objective](../lean/MasnHardness/Objective.lean) | `span_opt` | Directed path displays and disjoint branching spans give the same optimum. |
| `thm:board` | [Schedule](../lean/MasnHardness/Schedule.lean) | `board_score` | The comb and the routing network realize the matching offset for every admissible guard length. |
| `thm:specified` | [Size](../lean/MasnHardness/Size.lean) | `specified` | The specified construction has a quadratic vertex bound and the prescribed offset. |
| `cor:offset` | [Size](../lean/MasnHardness/Size.lean) | `exact_offset_reduction` | A cubic bound follows for the offset challenge. |
| `thm:compact` | [Size](../lean/MasnHardness/Size.lean) | `short_guard` | The shorter guard gives an offset independent of the number of triples. |
| `thm:prod` | [Product](../lean/MasnHardness/Product.lean) | `graft_general` | Grafting multiplies the optima even for unequal label sets. |
| `cor:prod` | [Product](../lean/MasnHardness/Product.lean) | `graft_opt` | The product identity specializes to equal input label sets. |
| `lem:power` | [Power](../lean/MasnHardness/Power.lean) | `power_score` | Iterated substitution preserves validity with explicit score and size bounds. |
| `thm:gap` | [Power](../lean/MasnHardness/Power.lean) | `fixed_factor_gap` | A fixed product of the shorter construction separates every fixed rational factor. |
| `thm:literal` | [LiteralScore](../lean/MasnHardness/LiteralScore.lean) | `literal_score` | Unsubdivided agreement on the switch construction has score one plus its independence number. |
| `thm:literal-gap` | [CloneCount](../lean/MasnHardness/CloneCount.lean) | `literal_gap` | The copied graph gives exact score twice the independence number plus one. |

## Definitions and dependencies

The [shared network record](../lean/MasnHardness/Draft.lean) checks labelled sinks, degrees, reachability and acyclicity. The [display relation](../lean/MasnHardness/Draft.lean) uses vertex injections and internally disjoint paths. [Spans](../lean/MasnHardness/Shape.lean) give an equivalent branching formulation.

The [named instance constructors](../lean/MasnHardness/Assignments.lean) build the actual graphs without consulting the matching optimum. The [routing table](../lean/MasnHardness/Board.lean), [group order](../lean/MasnHardness/Groups.lean) and [graft](../lean/MasnHardness/Graft.lean) include their graph validation dependencies. [Literal restriction](../lean/MasnHardness/Restriction.lean) uses remaining vertex sets and paths through removed vertices. The [switch](../lean/MasnHardness/Rig.lean), [frame](../lean/MasnHardness/Frame.lean), [second input](../lean/MasnHardness/Tower.lean) and [copy permutation](../lean/MasnHardness/Replicate.lean) specify the unsubdivided reduction.

The [scope report](REPORT.md) describes the boundary between the checked finite mathematics, the computational examples and the external complexity implications.
