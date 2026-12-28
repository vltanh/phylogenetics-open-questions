# Proof map

[Paper](paper.pdf) · [Definitions](../lean/ConstrainedSearch/Defs.lean) · [Challenge](../lean/palomar/ConstrainedSearch/Challenge.lean) · [Solution](../lean/palomar/ConstrainedSearch/Solution.lean)

The formal network has permanent arcs and a pair of parental options at each switch. The rank falls toward descendants. Each switching has unique parents and reaches every vertex from a root. The binary assumption bounds the children in a switching. The taxon hypotheses require sink vertices. The paper uses a rooted representation even for the unrooted split test. An edge separates the named sides when its descendant set contains either entire side and misses the other.

The predicate `Network.separate` requires disjoint supports of parent cycles over the switchings. The proof in `Cactus` derives row locality from that assumption. In particular, `actual_literal` and `constrained` concern reachability itself. Their inputs do not include a certificate of row locality. The Julia validator tests a sufficient graph condition via fundamental cycles.

The table uses the suffix of each declaration in `ConstrainedSearchChallenge`. The links lead to the proof modules.

| Paper label | Declaration | Meaning |
| --- | --- | --- |
| `lem:cycle` | [`arc_rank`](../lean/ConstrainedSearch/Influence.lean) | Ranks decrease along every retained arc. |
| `lem:cycle` | [`path_change`](../lean/ConstrainedSearch/Influence.lean) | A lost path traverses the switched reticulation. |
| `lem:cycle` | [`lost_side`](../lean/ConstrainedSearch/Influence.lean) | Loss of a descendant distinguishes the two possible parents. |
| `lem:cycle` | [`cycle_support`](../lean/ConstrainedSearch/Cactus.lean) | A vertex separating the parents lies on their cycle. |
| `lem:cycle` | [`cycle_local`](../lean/ConstrainedSearch/Cactus.lean) | Disjoint cycles limit each vertex to a single influence. |
| `lem:rows` | [`key_exact`](../lean/ConstrainedSearch/Influence.lean) | Agreement at the controlling bit determines membership. |
| `lem:rows` | [`sampled`](../lean/ConstrainedSearch/Influence.lean) | Baseline and one change reconstruct the entire row. |
| `lem:rows` | [`local_step`](../lean/ConstrainedSearch/Local.lean) | Local checks extend to all switchings. |
| `lem:rows` | [`sound`](../lean/ConstrainedSearch/Local.lean) | Certified rows are exactly reachability sets. |
| `lem:rows` | [`complete`](../lean/ConstrainedSearch/Local.lean) | Locality guarantees the existence of a certified table. |
| `lem:rows` | [`laminar`](../lean/ConstrainedSearch/Local.lean) | Intersecting descendant sets are nested. |
| `lem:cross` | [`crossing_witness`](../lean/ConstrainedSearch/Splits.lean) | A missing split in a binary tree has a crossing quartet. |
| `lem:cross` | [`incompatible`](../lean/ConstrainedSearch/Literal.lean) | A crossing pair of splits cannot be displayed together. |
| `thm:literal` | [`one_switch`](../lean/ConstrainedSearch/Literal.lean) | A split event in a certified table is constant or a literal. |
| `thm:literal` | [`complemented`](../lean/ConstrainedSearch/Filter.lean) | Negation preserves dependence on at most one bit. |
| `thm:literal` | [`displayed_literal`](../lean/ConstrainedSearch/Filter.lean) | Either polarity of a split test is constant or a literal. |
| `thm:literal` | [`actual_literal`](../lean/ConstrainedSearch/Cactus.lean) | The literal property holds for reachability in the original network. |
| `thm:filter` | [`sample_rule`](../lean/ConstrainedSearch/Filter.lean) | Single flips encode the polarity and the constant obstruction. |
| `thm:filter` | [`joint_sample`](../lean/ConstrainedSearch/Filter.lean) | A common witness satisfies independent restrictions on each bit. |
| `thm:filter` | [`feasible`](../lean/ConstrainedSearch/Filter.lean) | Existence needs no search over joint assignments. |
| `thm:filter` | [`constrained`](../lean/ConstrainedSearch/Cactus.lean) | The sample test decides actual simultaneous display and exclusion. |
| `thm:filter` | [`pairwise_test`](../lean/ConstrainedSearch/Filter.lean) | Pairwise compatibility suffices for one common switching. |
| `prop:weights` | [`product`](../lean/ConstrainedSearch/Filter.lean) | Independent switch weights factor over the permissible bits. |
| `prop:search` | [`search`](../lean/ConstrainedSearch/Filter.lean) | A fixed candidate comparison has exactly the same minimizers under screening. |

## Interpretation

Each individual display test is a constant or a Boolean literal. A false constant refutes feasibility by itself. Opposite constraints on a bit refute it jointly. This explains the inclusion of identical indices in the pairwise criterion. Setting all allowed weights to one gives the count of admissible assignments. Using independent parental probabilities instead gives their total probability.

Lean derives the literal property from ranked arcs and separated parent cycles. It proves the crossing witness, common-switching and pairwise criteria, the weight product and equality of minimizers at fixed scores. The manuscript gives the graph validator and complexity argument. The Julia code and timing comparison are executable experiments. The single-rule modes use the same literal classification. In the common-witness theorem, negating a split means that the chosen switching fails to display it. This differs from excluding any network that displays it in some switching.

The audit checks declarations for unexpected axioms and records the dependencies among paper results in `lean/.lake/route_deps.tsv`. The [paper routes](paper_routes.tsv) record the statement citations. The fixed-cost result allows ties, empty feasible sets and arbitrary real scores. It gives no guarantee of finding a global numerical optimum.
