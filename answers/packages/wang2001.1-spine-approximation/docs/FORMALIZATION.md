# Proof map

The [paper](paper.pdf) uses the network and profile definitions in [Defs](../lean/WangNetworkSpine/Defs.lean), the projection and packing predicates in [Common](../lean/WangNetworkSpine/Common.lean), the inductive schedule in [Plans](../lean/WangNetworkSpine/Plans.lean), and the lower-bound expressions in [Scores](../lean/WangNetworkSpine/Scores.lean). The target prefix is `WangNetworkSpineChallenge.` and the proof prefix is `WangNetworkSpineChallenge.Proof.`. See the [machine-readable map](theorem-map.tsv) and [verification commands](../VERIFICATION.md).

| Paper label | Module | Target | Mathematical statement |
| --- | --- | --- | --- |
| `lem:zero` | [Chain](../lean/WangNetworkSpine/Chain.lean) | `zero_profile_member` | Every projection contains the empty profile. |
| `lem:longest` | [Chain](../lean/WangNetworkSpine/Chain.lean) | `longest_chain_attained` | The supremum of chain lengths is attained. |
| `lem:single` | [Chain](../lean/WangNetworkSpine/Chain.lean) | `single_path_lower` | A chain cover with an exception set pays at least the spine cost in exceptions. |
| `thm:path` | [Assemble](../lean/WangNetworkSpine/Assemble.lean) | `one_spine_realizes` | A global mutation path plus terminal mixes realizes cost $H-L$. |
| `thm:plan` | [Peel](../lean/WangNetworkSpine/Peel.lean) | `schedule_exists` | A family containing zero has a schedule of private removals and paid rounds. |
| `thm:round` | [Round](../lean/WangNetworkSpine/Round.lean) | `schedule_lower` | Every realizing network charges distinct events to rounds and proves $2K+3r^2\le(18a+3)r$ for network cost $a$. |
| `thm:rebuild` | [Paid](../lean/WangNetworkSpine/Paid.lean) | `schedule_upper` | Replaying a schedule of allowance $K$ produces a labelled realization of cost at most $K$. |
| `thm:general` | [Guarantee](../lean/WangNetworkSpine/Guarantee.lean) | `general_ratio` | On any rooted matrix, a feasible cost has square at most $9(H-L)$ times the squared optimum, with a sharper product bound when the optimum exceeds one. |
| `thm:transfer` | [Compress](../lean/WangNetworkSpine/Compress.lean) | `recoding_transfer` | Projection, repetition and insertion of zero columns preserve each feasible cost in the direction of recoding. |
| `thm:compress` | [Compress](../lean/WangNetworkSpine/Compress.lean) | `compress` | Distinct nonempty supports supply an optimum-equivalent reduced matrix and recodings both ways. |
| `thm:partition` | [Partition](../lean/WangNetworkSpine/Partition.lean) | `partition_exists` | Reachability supplies a partition into conflict components. |
| `lem:off` | [Components](../lean/WangNetworkSpine/Components.lean) | `off_component_support` | A compatible outside site contains the whole union or lies in one fibre. |
| `lem:laminar` | [Laminar](../lean/WangNetworkSpine/Laminar.lean) | `attachment_family_laminar` | Attachment sets are laminar and nontrivial unions are distinct. |
| `lem:children` | [Laminar](../lean/WangNetworkSpine/Laminar.lean) | `fibre_children_exact` | The immediate listed children of a nontrivial union are the nonempty fibres of nonzero profiles. |
| `thm:decompose` | [Assemble](../lean/WangNetworkSpine/Assemble.lean) | `decomposed_spines_realize` | Successive component paths realize the sum of local spine costs. |
| `lem:haplotype` | [Lower](../lean/WangNetworkSpine/Lower.lean) | `projected_haplotype_lower` | On any projection, each profile after the root requires a gain or a recombination to appear first. |
| `thm:pack` | [Charge](../lean/WangNetworkSpine/Charge.lean) | `separated_lower` | A separated packing of visible conflicts lower bounds the network cost. |
| `thm:charge` | [Charge](../lean/WangNetworkSpine/Charge.lean) | `published_conflict_component_lower` | The component count is a valid lower bound. |
| `thm:cert` | [Certificate](../lean/WangNetworkSpine/Certificate.lean) | `certified_approximation` | Comparing global and decomposed spines gives a feasible cost bounded in terms of width and the basic certificate. |
| `thm:saturated` | [Certificate](../lean/WangNetworkSpine/Certificate.lean) | `exact_saturated_chain` | A saturated chain attains the global haplotype bound. |
| `thm:one` | [Certificate](../lean/WangNetworkSpine/Certificate.lean) | `exact_one_per_component` | Unit local costs attain the nontrivial component bound. |
| `thm:agg` | [Aggregate](../lean/WangNetworkSpine/Aggregate.lean) | `aggregate_lower` | The joint projection gives the excess sum and a unit bonus if it is positive. |
| `thm:linear` | [Certificate](../lean/WangNetworkSpine/Certificate.lean) | `span_bound` | Total conflicting width plus the excess sum bounds the decomposed cost. |
| `thm:combined` | [Guarantee](../lean/WangNetworkSpine/Guarantee.lean) | `combined_ratio` | The combined lower certificate controls the optimum and the schedule, square and width guarantees simultaneously. |

## Connecting arguments

[Frame](../lean/WangNetworkSpine/Frame.lean) represents a topologically indexed network under construction. [Build](../lean/WangNetworkSpine/Build.lean) maintains the set of available profiles and a set containing every sink state. [Finish](../lean/WangNetworkSpine/Finish.lean) appends a distinct leaf for each input label, preserving the recombination count. [Grow](../lean/WangNetworkSpine/Grow.lean) and [Spine](../lean/WangNetworkSpine/Spine.lean) create a local path with fresh sites and off-chain mixes. [Attach](../lean/WangNetworkSpine/Attach.lean) proves how the common projection on already inserted sites changes the profile family.

[Plain](../lean/WangNetworkSpine/Plain.lean) treats paths whose entered vertices have one parent. [Width](../lean/WangNetworkSpine/Width.lean) bounds the maximal layer of any subfamily by $3a-i$ when the current family is shared and $i$ events have been charged. A path to a maximal carrier of the gained site continues to a marker, so all layers can use the same marker set. [Round](../lean/WangNetworkSpine/Round.lean) keeps an available event set covering every ordinary ancestor that is a recombination. A latest active gain forces a discarded profile to remove an event from this set. [Meld](../lean/WangNetworkSpine/Meld.lean) constructs unions without discarding a sink. [Paid](../lean/WangNetworkSpine/Paid.lean) extends the union by fresh sites and completes each missing profile.

[Visible](../lean/WangNetworkSpine/Visible.lean) tracks just the bits of remaining witnesses at live labels. [Charge](../lean/WangNetworkSpine/Charge.lean) lowers the largest occupied index while charging lost visibility to different recombinations. [Aggregate](../lean/WangNetworkSpine/Aggregate.lean) counts the joint profiles on the selected components without assuming that local optima add.

## Formal scope

`Realizes` requires a root at index zero, edges from earlier parents, one or two parents at every nonroot vertex, irreversible ordinary edges, coordinatewise inheritance, uniqueness of each gain, and exactly the labelled sinks. A schedule is an inductive relation. Its existence, bounds for every allowed execution and reconstruction of a network within the allowance are mathematical theorems. Square inequalities avoid roots and division. Natural subtraction truncates at zero. The manuscript discusses runtime, state-class paths and the exact finite search. Lean does not evaluate the [Python program](../checks/construct.py) or its deterministic tie choices.
