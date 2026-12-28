# Proof map

The [paper](paper.pdf) and [model](../lean/NetworkNodalBounds/Model.lean) use finite rooted simple directed graphs. Boolean adjacency records arcs. A path is a nonempty list of vertices with specified endpoints and arcs at consecutive pairs. `IsTCTC` requires a rooted acyclic graph, bijective leaf labels, the tree and hybrid degree constraints, a tree child at each internal vertex and a time assignment. `IsBinary` bounds both degrees by two. A strict ancestor dominates the vertex in the sense of lying on every root path. Equality is allowed.

`IsGreatest` for the set of realizable distances combines an attained value and a bound for arbitrary networks. Working with labelled representatives gives the same answer as passing to isomorphism classes. Event arrays may describe a representative more than once.

## Results in `NetworkNodalBoundsChallenge`

| Paper | Lean declarations | Proof |
| --- | --- | --- |
| `lem:path` | `Network.split_entry` | [Paths](../lean/NetworkNodalBounds/Paths.lean) compare ancestors using a common dominated descendant. [Graph](../lean/NetworkNodalBounds/Graph.lean) extracts an attained minimum and proves depth and positivity bounds. |
| `thm:events` | `program_valid`, `Plan.decoded` | [Slots and links](../lean/NetworkNodalBounds/Ports.lean) determine first slots and immediate neighbours. [Decoding](../lean/NetworkNodalBounds/Decoded.lean) checks degrees, time, reachability and acyclicity. |
| `lem:wires` | `wiring`, `Wires.older`, `Wires.post_inj`, `Wires.post_surj` | [Continuation paths](../lean/NetworkNodalBounds/Wires.lean) terminate at unique leaves. [Birth times](../lean/NetworkNodalBounds/Lines.lean) give an order. [Compression](../lean/NetworkNodalBounds/Events.lean) supplies the slot bijection. |
| `thm:recover` | `program_complete`, `Wires.realize` | [Encoding](../lean/NetworkNodalBounds/Encode.lean) checks adjacency in both directions, including multiple births at one time. |
| `lem:travel` | `split_recurrence`, `Plan.bound`, `Plan.split_bound`, `Relabel.split` | [Budget recurrence](../lean/NetworkNodalBounds/Travel.lean) identifies path lengths and dominators by vertex deletion. [Isomorphisms](../lean/NetworkNodalBounds/Relabel.lean) preserve paths and split lengths. |
| `thm:diameter` | `exact_diameter` | [Support formula](../lean/NetworkNodalBounds/Formula.lean) uses complementary subsets and chooses both maximizing arrays independently. |
| `thm:arithmetic` | `arithmetic_diameter` | [Finite sums](../lean/NetworkNodalBounds/Power.lean) use an explicit base. [Counting terms](../lean/NetworkNodalBounds/Generating.lean) extracts the leading exponent with `Nat.log`. |
| `lem:credit` | `Plan.higher`, `Plan.credit_path`, `Plan.depth_cap` | [Birth ranks](../lean/NetworkNodalBounds/Ranks.lean) and the [strictly increasing potential](../lean/NetworkNodalBounds/Credit.lean) bound path length, including links at equal time. |
| `lem:depth`, `thm:ordinary` | `depth_envelope`, `network_upper_bound` | [Depth capacities](../lean/NetworkNodalBounds/Envelope.lean) combine the two ranks of each label before summing. |
| `lem:penalty` | `Plan.deficit`, `Plan.charge`, `selected_penalty` | A [tree slot on an ancestral line](../lean/NetworkNodalBounds/Ancestors.lean) dominates its own tip. [Distinct ranks](../lean/NetworkNodalBounds/Penalty.lean) give a quadratic loss on any selected entries. |
| `lem:balance`, `thm:bound` | `balance`, `refined_upper` | The [square estimate](../lean/NetworkNodalBounds/Allowance.lean) separates subset size and birth rank. [Rows](../lean/NetworkNodalBounds/Rows.lean) partitions entries and sums each rank once per network. |
| `lem:family` | `family_network_valid`, `Family.valid` | [Neighbour lists](../lean/NetworkNodalBounds/Rails.lean), [degrees](../lean/NetworkNodalBounds/RailDegrees.lean) and [time](../lean/NetworkNodalBounds/RailValid.lean) certify the binary network. |
| `lem:parents` | `Family.dom_A`, `Family.dom_right` | [Dominator paths](../lean/NetworkNodalBounds/RailDominators.lean) follow unique parents or intersect at the hybrid. |
| `lem:paths` | `Family.path_lower`, `Family.path_exact` | The [cost table](../lean/NetworkNodalBounds/RailCosts.lean) gives [path lower bounds and equality paths](../lean/NetworkNodalBounds/RailTravel.lean). |
| `lem:splits` | `family_split_formula` | [Least ancestors](../lean/NetworkNodalBounds/RailCommon.lean) distinguish pairs involving the fixed leaf and pairs entirely within the core. |
| `lem:mass` | `Family.distance`, `Family.mass_eq` | [Decomposition](../lean/NetworkNodalBounds/RailPairs.lean) and [row sums](../lean/NetworkNodalBounds/RailTotals.lean) give the total core mass. |
| `lem:column` | `Family.inside_bound` | [Endpoint comparisons](../lean/NetworkNodalBounds/RailCharges.lean) absorb the fixed column's possible gain. |
| `lem:motion` | `Family.motion_eq`, `Family.motion_le` | [Midpoint distances](../lean/NetworkNodalBounds/RailMotion.lean) give the displacement bound and equality for reversal. |
| `thm:reverse`, `cor:witness` | `reverse_attains`, `fixed_leaf_family_diameter`, `binary_witness` | [Reversal](../lean/NetworkNodalBounds/RailReverse.lean) attains the family diameter and gives a binary witness for the full class. |

The [target manifest](../lean/scripts/targets.json) lists the interfaces. The [auxiliary manifest](../lean/scripts/routes.json) identifies proof dependencies for comparison with [manuscript references](paper_routes.tsv). See [verification](VERIFICATION.md) for reproduction.

The complexity analysis and asymptotic coefficients follow in the paper from finite formulas. Numerical evaluations, including the search using permutations, are independent computations outside Lean.
