# Verification and proof map

[Defs.lean](../lean/ParsimonyMatching/Defs.lean) represents a binary topology by one side per nontrivial split. A split and its complement are equivalent. [ChangeDefs.lean](../lean/ParsimonyMatching/ChangeDefs.lean) includes the pendant edges and defines a binary site's score as the minimum cardinality of a selected edge subset giving the correct odd-parity set up to complement. A choice of the pendant edges on one side always realizes the site.

The proof names are in `ParsimonyMatchingProof`. [Main.lean](../lean/ParsimonyMatching/Main.lean) lists their statements in `ParsimonyMatchingResult`. [Comparator](../lean/palomar/ParsimonyMatching/comparator.json) checks the corresponding public targets in `ParsimonyMatchingChallenge`.

| TeX label | Lean targets | Meaning |
| --- | --- | --- |
| `prop:changes` | `length_one_iff`, `binary_score_eq` | An empty change set gives a constant site. A singleton gives exactly its split. Two pendant changes suffice for a doubleton. |
| `lem:binary` | `binary_completion`, `binary_maximal` | Maximal nested families, oriented away from one taxon, give binary split systems. The maximality direction is the lemma `binary_maximal`. |
| `lem:lift` | `split_lift` | Simultaneous extension exists exactly when all nontrivial restrictions are displayed. The proof uses `nested_lift` and binary completion. |
| `thm:matching` | `matching_extension`, `exact_matching_bound`, `binary_matching_optimum` | All allowed matchings are realizable. A maximizing matching gives both the minimum formula and the minimum over change sets. A feasible witness suffices even when the supplied partial list uses redundant split orientations. |
| `eq:mixed` | `mixed_score_bound` | Independent lower bounds for other sites add to the doubleton bound under nonnegative weights. The local bounds are inputs. |
| `eq:dual` | `dual_upper_bound` | Coverage on a matching bounds its weight by the objective. Coverage on every allowed edge lets this apply to every allowed matching. |
| `prop:force` | `incumbent_forces_split`, `binary_incumbent` | The abstract margin test takes a penalty implication as input. For a binary site the proof derives the penalty from the change minimum and a lower bound for the other sites. |
| `thm:payments` | `mixed_dual_certificate` | Matching duals certify each residual payment budget and cover the remaining discounted edge weights. The conclusion bounds the sum of binary lengths with weights. |
| `prop:block` | `block_exact` | When every pair conflicts and the residual weight covers a matching dual, the joint lower bound is attained by a tree displaying the residual split. |
| `prop:crossing` | `crossing_changes` | Each crossing cherry forces a distinct pendant change. Equality requires a whole side. |
| `lem:cherries` | `two_cherries` | A minimal displayed cluster on either side of an internal split contains a displayed pair. |
| `thm:discount` | `crossing_certificate` | The per-crossing inequality and the minimum cherry count justify a common shift. A positive shift requires all pairs in the input graph before topology tests. |
| `thm:threshold` | `crossing_block_optimum` | If disjoint unit pairs exhaust a smaller side, the lower bound and a realizing tree are proved for every nonnegative rational block weight. |
| `prop:recode` | `indicator_edge_identity`, `indicator_score_bound`, `recoding_edges` | The cost identity and minimization inequality apply to explicit edge endpoint states. The induced binary changes must realize their leaf indicators. |
| `prop:cuts` | `recoding_cuts` | Edgewise cut charges give a total bound from the induced binary assignment costs and specified lower bounds. |
| `thm:panel` | `fractional_panel_upper`, `fractional_panel_attainment` | The best fractional packing of the star excess function is evaluated by double counting and uniform weights. The identification of that excess uses the matching theorem in the paper. |

## Scope

For a conventional tree, the correspondence between a vertex assignment and its changed edges follows by propagating bits from a root. Choosing the opposite side of any selected split complements the output parity set. The paper uses the splits-equivalence theorem to identify the split systems with graph trees, and applies the recoding bound to an optimal multistate graph assignment. Lean works within the split and edge models. Edmonds' algorithm, strong duality, the bit-length argument and the construction of example prices are manuscript arguments. Lean checks weak duality with the stated certificate inequalities.

## Reproduction

From the package directory run the following with Python 3.10 or later and Lean as pinned in `lean/lean-toolchain`.

~~~sh
python3 -B checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
~~~

The Python checks enumerate graphs by pendant insertion, score them by Fitch recursion and solve matching independently by a subset recurrence. They test parity minimization on every binary pattern at five and six leaves, seeded topology constraints at five through seven leaves, exact rational charges and odd-set prices, ternary recoding and the fractional star calculation. The table optima come from full enumeration. The large block example uses Fitch recursion on explicit trees for the competing topologies and a matching cover for the lower bound. The seeded constraints sample possible restrictions.

The Challenge contains statement placeholders. The Solution and library build without placeholders. The axiom audit traverses all declarations in these modules, including private helpers. The local Comparator replay accepted the statements under the Lean kernel, NanoDa and verified con-ron. Run `python3 scripts/sync_targets.py` from the Lean directory to regenerate the wrappers, Comparator target list and audit references from Main.
