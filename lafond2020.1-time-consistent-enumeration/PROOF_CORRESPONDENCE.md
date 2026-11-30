# Manuscript and Lean correspondence

All target names below are in namespace `TimeConsistentEnumeration`. The generated Palomar Challenge and Solution reproduce the source signatures exactly; `checks/prepare_submission.py --check` verifies this correspondence without running Lean.

| Manuscript statement | Source target | Scope |
|---|---|---|
| Theorem 1: positive-triple conditioning | `EventGraph.actual_conditioning` | Explicit informative triples and the full A1–A4 auxiliary event graph, with concrete LCA structure. |
| Corollary 2: several constraints | `EventGraph.many_conditioning` | Iteration of actual attachments, with fresh vertex types, for every finite list of valid triples. |
| Corollary 3: ordinary GTC is an extension oracle | `EventGraph.extension_iff` | Equivalence of existential witnesses over a dependent family of candidate species structures. |
| Theorem 4: exact code enumeration | `species_code_enumeration` | Unique feasible objects from an injective fixed-length code, displayed-prefix equivalence and an ordinary constraint-decision contract. |
| Lemma 5: stability of ownership | `owner_interval` | Least-coded ownership is unchanged throughout an intermediate refinement interval. |
| Lemma 6: hereditary deletion predicate | `goodDeletion_downward` | Valid deletion sets are downward closed under the stated refinement-closure hypothesis. |
| Theorem 7: complete and unique owned cover | `hierarchy_enumeration` | Every feasible hierarchy has exactly one feasible binary owner and valid deletion set. |

The eighth submission target, `codePossible_oracle_of_constraints`, is a supporting result used by Theorem 4. It connects ordinary displayed-constraint decisions to exact completion tests, including the off-depth guard. It is not an additional numbered manuscript theorem.

## Explicit background and boundaries

The source contracts credited in Section 2 are the published time-consistency characterization, refinement closure and GTC decision algorithm, together with classical rooted-triple representation and BUILD. Their proofs are not included in this Lean development. The numbered statements retain their exact algebraic hypotheses and are then applied to the biological model in the manuscript.

The concrete new conditioning reduction is expanded in the proof library; it is not assumed as an oracle axiom. Source-model observability preservation, polynomial construction of canonical binary refinements, RAM delay/space accounting and implementation refinement are mathematical arguments in the manuscript, not Lean-certified complexity or executable-extraction claims. The Python implementations provide independently checked reference algorithms.

The draft contains 43 source theorems across eight modules. The proof library and Solution contain no admissions or custom axioms; the Challenge has eight intentional holes. Source and mathematical review are complete for this draft, but elaboration, compilation, kernel checking, Comparator and NanoDa execution have not been performed.
