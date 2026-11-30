# Paper-to-Lean correspondence and boundaries

Question resolution: **Claimed**. Formalization: **Partial**, source-reviewed and
uncompiled. The 16 targets are independently stated in the Challenge using only
Mathlib and copied canonical definitions. The Solution uses identical headers.

| Paper statement | Lean targets | Exact scope |
| --- | --- | --- |
| Lemma 2.1, endpoint equivariance | `span_inter_lift`, `mergeGap_lift`, `bottomUp_lift` | Strictly increasing integer boundary maps; literal interval intersections, containment/equality-dependent labels, and recursive bottom-up gap lists. |
| Theorem 2.2, local row equivalence | `rowRule_inflate_iff` | Pullback along a map with a section; the choice applies to a whole gap. |
| Theorem 2.2, no partially retained blocks | `rowRule_fiberConstant`, `generated_fiberConstant` | The parent constancy implication and induction over a ranked parent map. Raw row constancy is a conclusion. |
| Theorem 2.2, complete generated-history bijection | `generated_inflate_iff`, `generated_unique_quotient` | All generated histories, not independent combinations of marginal rows. |
| Corollary 2.3, optimal-history transfer | `optimum_inflate_iff`, `optimum_unique_quotient` | Explicit `rawSpec` and `blockSpec` hypotheses identify each optimizer predicate with its own generated-history predicate. Both hypotheses are required. |
| Corollary 2.3, marginal graph transfer | `marginal_graph_transfer` | Additionally assumes the published compressed graph's exact path-support characterization `graphSpec`; transfers one vertex's support. |
| Lemma 3.1, physical deletion cost | `step_idempotent`, `scan_stutter`, `events_stutter`, `deletion_cost_stutter` | Three-symbol scan skips parent-absent columns; positive site multiplicities; equality of actual edge-run counts and their finite sum. |
| Section 4, vertex bound arithmetic | `vertex_storage_bound` | `q <= b+1` implies `n*(q+2) <= n*(b+3)`. This arithmetic lemma is not a formal runtime analysis. |
| Theorem 1.1, DPP application | Combination of the preceding transfer and cost targets | The instantiated DPP theorem uses Moutet et al.'s published correctness and graph results. The source-to-formal-datatype instantiation remains handwritten, with hypotheses disclosed in the theorem and paper. |

## Published premises

Moutet, Rivals and Pardi, main Theorem 1, characterizes all optimal extensions by
their bottom-up/top-down rules. Main Theorem 2 identifies the marginal graph's
paths with exactly the possible node rows. The supplement's Lemmas 9--11 already
establish the boundary count and inheritance of gap endpoints. Main Theorem 4
and supplementary Proposition 5 supply the linear graph bound and planarity.

The transfer declarations have no hidden axiom for these results. Their explicit
hypotheses are logical assumptions visible in every Challenge/Solution signature.
The proof does not assume the new all-optima block-constancy conclusion.

## Deliberately unmechanized parts

- Encoding an arbitrary concrete input alignment/tree into the abstract ranked
  parent map and proving the imported MRP characterizations from scratch.
- The identification of raw integer site intervals with the fibers of the
  compression map, beyond the formal endpoint and label-equivariance lemmas.
- Planarity, pointer-array implementation refinement, bit accounting, and full
  operation-count analysis. Their mathematical argument appears in Section 4.
- Ordinary DAG counting, weighted longest/shortest paths, and rank/unrank
  algorithm proofs. These are implemented and exactly checked, not claimed as
  new formal theorems.

Lean was not run. Static synchronization and mathematical source review cannot
exclude elaboration errors. Comparator and NanoDa configuration is prepared;
neither tool nor the supplied `#print axioms` entry point has been executed.
