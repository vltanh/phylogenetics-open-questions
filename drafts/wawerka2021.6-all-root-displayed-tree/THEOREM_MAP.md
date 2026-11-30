# Paper ↔ Lean statement and proof map

**Formalization status: complete source draft, uncompiled.** Names below are
in namespace `AllRoot`; independent Palomar targets use `AllRootChallenge`.
No target assumes the all-root identity or the weighted optimum it proves.

| Paper statement | Lean targets | Same proof and scope |
|---|---|---|
| Theorem 1, complete all-root profile | `all_root_profile`, `literal_network_profile` | Structural induction over the actual two components obtained by cutting an initial edge. `rootingsBelow` explicitly constructs each complementary component; `fastBelow` uses the already computed inward and outward values. |
| Theorem 1, allowed roots and child order | `allowed_root_profile`, `host_join_comm`, `rootVisits_comm` | Restrict the identical indexed output lists. DC's row join and virtual-root objective are commutative. Arbitrary algebras use the traversal's specified child order. |
| Lemma 2, output edges and row cells | `roots_length`, `two_rows_per_edge`, `exact_row_cell_count` | One inward row per node, two outward rows per fork. Counts refer to the stated memoized schedule, not raw Lean reduction time. |
| Theorem 1 offset and Lemma 2 rooted arcs | `constant_rooted_edge_count` | Rerooting preserves the sum of the two component-node counts; inserting the root adds one gene arc. The same integer is subtracted from every rooting. |
| Lemma 3, single/common completion iff regular | `regular_iff_completion`, `shared_completion_iff` | Select true exactly where it is demanded. A completion cannot select both Boolean values at one reticulation. |
| Theorem 4(a), weighted lower bound | `weighted_lower` | Sum the inequalities after multiplication by nonnegative weights. The source lower-bound premise remains explicit. |
| Theorem 4(b), one common optimal switching | `regular_joint_optimality` | Regularity of the union produces one switching completing each nonzero-weight gene's demands. The per-gene rooted certificate gives attainment at its selected root. `joint_optimality` then combines attainment and the common lower bound. |
| Theorem 4(b), zero weights | `zero_weight_attainment` | Zero-weight terms vanish and impose no completion requirement. |
| Theorem 4(c), exact two branches | `bool_branch_cover`, `branch_minimum` | Every switching selects false or true at the chosen reticulation. The feasible-set union suffices; the two displayed-tree sets may overlap. |
| Remark after Theorem 4, weight sign | `negative_weight_invalid` | Explicit arithmetic counterexample to multiplying a lower bound by a negative weight. |
| Corollary 5, recursion-node bound | `maxCalls_exact`, `search_call_bound` | Induction proves the exact complete binary-search count and bounds any search shape of depth at most `r`. |

## Literal finite-network recurrence

`Host` contains a finite topologically ordered DAG. `HostKind`, `tau`,
`upper`, `extend`, `atomBase`, `forkBase`, `hostAlgebra`, and `rootVisits`
implement the paper's row expressions using `WithTop Nat`. They do not
substitute a black-box “correct relaxation” for the new message theorem.
`literal_network_profile` specializes the proved all-root identity to this
actual row algebra. Repeated labels are allowed in `Tree`.

## Precise semantic boundary

The original source proves the rooted graph/scenario/LCA lower bound and
the fact that completing all directly or potentially used reticulation arcs
realizes the regular rooted witness. This package credits those results
instead of reproducing their formal graph theory.

In `regular_joint_optimality`, a feasible point `S` means a common displayed
tree together with an allowed root for every gene. `candidate s` has the
selected roots and the tree displayed by switching `s`. `lower` is the
per-gene lower bound for every feasible point; `realizes` is the per-gene
rooted certificate for every switching completing that gene's demands.
The conclusion derives the **new** common attaining switching and global
weighted minimum from regularity of the union. Admissibility of switching
outputs is explicit. It does not presuppose common attainment.

`bool_branch_cover` gives the switching partition. `branch_minimum` only
needs a cover of feasible objects, so suppression may identify displayed
trees from different branches. The graph suppression correspondence and
preservation of the tree-child class are existing source facts used in the
paper's Corollary 5, not extra Lean axioms.

The abstract `fastBelow` uses list concatenation, and `upper` is a functional
evaluator. These definitions specify the returned values. The implementation
stores each directed row once and schedules dependencies with a queue; the
Lean count describes that schedule. Python execution, data structures,
bit complexity, graph contraction, and memory reclamation are not claimed
to be formally verified. The total asymptotic bound in Corollary 5 combines
the proved counts with the paper's explicit implementation argument.

This is the complete scope of the source-reviewed formal draft. No
kernel verification has been performed.
