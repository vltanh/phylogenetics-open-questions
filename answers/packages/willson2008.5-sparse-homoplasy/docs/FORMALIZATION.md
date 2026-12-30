# Formalization guide

The [manuscript](paper.pdf) uses finite, named directed graphs. [Defs](../lean/SparseHomoplasy/Defs.lean) gives the network by a finite set of arcs, an embedding of the sampled names and the name of the root. A history stores a Boolean value per site and vertex and an optional origin per site. On a clean column the contribution from a parent at a hybrid is the intersection of their positive sites. `SparseAt` counts changes entering normal vertices. A normal origin must have a zero parent and is exempt from the extra-gain count. `Witnesses` requires origins for each nonroot normal vertex and a loss from each hybrid parent. Both are counted on the specified clean subset.

`Clock` imposes strict level increase, equal parental levels one unit below a hybrid, indegree two at a hybrid, indegree one at each of its parents and at most one hybrid child per parent. `Branching` requires at least two normal children at hidden vertices and three at hidden grandparents of hybrids. The full genome theorem derives this from the degree bound when the gain and loss budgets sum to a positive number. The clock map is a witness to the domain and is absent from the decoder input.

## Proof map

[Solution](../lean/palomar/SparseHomoplasy/Solution.lean) exports the listed names in `SparseHomoplasyChallenge`. Each proof invokes the theorem of the same name in `SparseHomoplasy.Proof`. [Main](../lean/SparseHomoplasy/Main.lean) exposes the original catalogue interfaces as well. The labels below occur in [the TeX source](paper.tex).

| Label | Result | Argument |
| --- | --- | --- |
| `lem:clock` | `clock_structure` | [Time](../lean/SparseHomoplasy/Time.lean) and [Paths](../lean/SparseHomoplasy/Paths.lean) derive root reachability, acyclicity, shortcut exclusion and normal sample paths. |
| `lem:literal` | `literal_walk` | [Time](../lean/SparseHomoplasy/Time.lean) checks the cyclic word through a repeated hybrid. |
| `lem:repeat` | `reverse_repeats` | [Time](../lean/SparseHomoplasy/Time.lean) uses the periodicity of the adjusted levels and the unique hybrid child rule. |
| `thm:cycle` | `clean_ambiguity` | [Cycle](../lean/SparseHomoplasy/Cycle.lean) verifies the clock, sampled sibling alternative, clean sites, markers and a distinguishing labelled arc by kernel reduction. |
| `thm:pattern` | `clean_pattern` | [Origins](../lean/SparseHomoplasy/Origins.lean) compares the origins through a common upper bound on normal paths, then recovers states by tracing sample paths back. The fixed-graph hypothesis permits arbitrary hybrid indegree. |
| `lem:budget` | `clean_sparse` | [Fan](../lean/SparseHomoplasy/Fan.lean) excludes a positive parent at the origin by acyclicity and checks both transition counts. |
| `thm:merge` | `robust_merge` | [Stage](../lean/SparseHomoplasy/Stage.lean) proves a clean profile gap by levels. [Robust](../lean/SparseHomoplasy/Robust.lean) transfers it to Hamming tests on arbitrary profiles agreeing on the retained clean set. |
| `thm:step` | `robust_step` | [Stage](../lean/SparseHomoplasy/Stage.lean), [Pair](../lean/SparseHomoplasy/Pair.lean) and [Robust](../lean/SparseHomoplasy/Robust.lean) prove private-site soundness, pair-site soundness and existence of a terminal move under noise. |
| `lem:pair` | `pair_unique` | [Procedure](../lean/SparseHomoplasy/Procedure.lean) excludes a third large pair support by inheritance from an active parent. |
| `lem:size` | `size_bound` | [Procedure](../lean/SparseHomoplasy/Procedure.lean) counts the disjoint sets of normal children of hidden vertices. |
| `thm:clean` | `clean_topology` | [Reduction](../lean/SparseHomoplasy/Reduction.lean), [Compare](../lean/SparseHomoplasy/Compare.lean) and [Topology](../lean/SparseHomoplasy/Topology.lean) prove named isomorphism by an induction on the total live size. |
| `lem:retain` | `retained_witnesses` | [Topology](../lean/SparseHomoplasy/Topology.lean) bounds the number of erased sites in each family. |
| `thm:common` | `common_clean_topology` | [Topology](../lean/SparseHomoplasy/Topology.lean) restricts both histories to the intersection. This transfer takes `CleanIdentifies` as a parameter. |
| `thm:frequent` | `frequent_clean_panel` | [Topology](../lean/SparseHomoplasy/Topology.lean) assigns a clean history to each representative and uses `CleanPatternDetermines` to transport every witness. |
| `thm:filtered` | `native_frequent` | [Recovery](../lean/SparseHomoplasy/Recovery.lean) proves both clean premises on the specified graph domain and compares the filtered histories. |
| `lem:fan` | `normal_child_fan` | [Paths](../lean/SparseHomoplasy/Paths.lean) and [Fan](../lean/SparseHomoplasy/Fan.lean) convert normal paths to list witnesses and separate paths by unique predecessors. |
| `thm:cert` | `certified_states` | [Fan](../lean/SparseHomoplasy/Fan.lean) injects paths with opposite endpoint state into their change arcs. At most one gain is exempt. |
| `thm:fan` | `full_fan_recovery` | [Fan](../lean/SparseHomoplasy/Fan.lean) proves the equivalence between the positive test and the hidden state at the degree threshold. |
| `thm:fixed` | `same_realized` | [Recovery](../lean/SparseHomoplasy/Recovery.lean) transports a sparse history through an isomorphism and decodes on common fans. |
| `thm:recover` | `native_recovery` | [Recovery](../lean/SparseHomoplasy/Recovery.lean) gives a named isomorphism matching every binary value under the graph, witness and mutation hypotheses. |
| `thm:trees` | `tree_ambiguity` | [Trees](../lean/SparseHomoplasy/Trees.lean) checks the clock trees and base columns, then repeats each column using a product of finite index types. |
| `thm:top-sharp` | `sharp_witness_topology` | [Trees](../lean/SparseHomoplasy/Trees.lean) extracts the witness and ambiguity statement. |
| `thm:alignment` | `sharp_alignment` | [Star](../lean/SparseHomoplasy/Star.lean) counts the allowed gain and loss arcs on the parametric tree. [Sharp](../lean/SparseHomoplasy/Sharp.lean) adjoins identical clean markers at arbitrary multiplicity. |
| `thm:sharp` | `sharp_fan` | [Sharp](../lean/SparseHomoplasy/Sharp.lean) restricts to the ambiguous site. |

## Peeling argument

`Stage` stores the live set `U`, active set `A` and retained clean sites `S`. Inactive live vertices have all their original children and were originally hidden. The noisy tests use a panel `P` containing `S` and a history `K` whose bits agree at active vertices on `S`. Only the bits of `K` matter. The clean tests in [Pair](../lean/SparseHomoplasy/Pair.lean) and the clean separation in [Stage](../lean/SparseHomoplasy/Stage.lean) are common ingredients of both the induction and the noisy tests.

`Stage.drop` removes a terminal and activates its parents. `Stage.strip` retains a terminal hybrid and removes its origin columns. The mixed case in `Stage.match_normal` cannot occur because the residual profile of a stripped hybrid is fresh and terminal. A matching parent would therefore have been inactive and must retain a child. `Stage.compare_by_size` compares sets of live profiles and directed arcs on profiles. `Stage.to_iso` turns these equalities into a bijection fixing the original names.

The public end-to-end claim compares any two legal explanations, which may have different vertex counts and clean sets. The Python implementation of the loop, suppression of temporary identifiers and its runtime analysis are separate from the Lean proofs of local decisions, reduction invariants, uniqueness and state recovery. See [verification](../VERIFICATION.md).
