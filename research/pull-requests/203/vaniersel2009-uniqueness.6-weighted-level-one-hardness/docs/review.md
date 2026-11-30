# Fidelity and review record

## Primary scope after continuation

The primary result now addresses an actual set of distinct unweighted triplets. The previous weighted-only limitation is removed by private arc taxa, not observation duplication or assumed clone agreement.

`UnweightedDefs.lean` defines distinct global, variable, and private taxon constructors. A triplet is an unordered cherry finite set and an outgroup. `observation` lists nine observations per arc; `inputTriplets` is their finite image, and `inputScore` sums ordinary display indicators over that set.

`UnweightedBridge.lean` proves properness, observation injectivity modulo cherry order, cardinality `9m`, and equality between set scoring and block arithmetic. First-separation uniqueness for a fixed pair synchronizes every fully satisfied block through global anchors `a,c`. A failed block scores at most eight. No private-placement agreement is assumed.

`UnweightedMain.lean` proves strict-order refinement, canonical score and distinct addresses, exact optimum `8m+MAS`, constants `(17,1)`, relative approximation transfer, and the constructive `17/18` guarantee. `UnweightedOccurrences.lean` counts incidence in the actual set and proves occurrence at most nine outside two global anchors for degree-three sources.

The earlier five weighted proof modules are retained. Their concrete port semantics, four-anchor recognition, guards and rank-refinement lemmas are reused. The weighted exact optimum is supplementary; it does not substitute for the actual-set proof.

## Reviews

The originating agent reviewed the definitions and proofs. The supervising agent independently checked the private-leaf construction, shared first separation, all score inequalities, occurrence counts and canonical realization. Its source review specifically covered observation injectivity/properness, the sum-image/product-index bridge and definitional relabelling in `common_rank`. No mathematical flaw was found. A routine equality/inequality case-split issue in the occurrence proof was caught and corrected before packaging.

The inherited scaffold and guard proofs also received a separate agent review, including four-anchor completion and tie refinement. Independent concrete-DAG tests use reticulation switchings and lowest common ancestors rather than the formal port predicate.

These are AI-agent mathematical/source reviews. **No Lean compilation, elaboration, kernel check, Comparator run, NanoDa run, or human line-by-line review occurred.** Tactic or elaboration adjustments may remain. Absence of placeholders is not successful compilation.

## Exact formalization boundary

Challenge definitions are copied verbatim from `Defs.lean` and `UnweightedDefs.lean`. Target signatures are checked against explicit source modules, avoiding ambiguity between old weighted and new unweighted names. Challenge imports only Mathlib and has intentional target placeholders. Library and Solution contain no `sorry`, `admit` or introduced `axiom`.

The following bridges are explicit background, not hidden source assumptions:

1. Standard graph-to-gall-code decomposition preserving triplets by the local switching table. The paper specifies it; independent actual-DAG tests corroborate it finitely.
2. Expansion of the canonical injective code to a valid one-gall graph. Private bottom taxa share a binary subtree, so simplicity is not claimed. For the physical nonempty source, isolated vertices are removed so declared labels equal the input leaf set; the occurrence formulas certify support.
3. Polynomial runtimes and complexity-class definitions. Optimization identities and approximation-loss inequalities are formalized.
4. APX-hardness of MAS, its maximum-total-degree-three restriction and the Unique Games gap are cited external results. The standard one-third caterpillar APX membership argument is explained in prose.

The paper does not claim dense-input hardness, higher-level hardness, a simple-network optimum, or a `17/18` approximation on arbitrary inputs.

## Checks

`unweighted_dag_audit.py` checks distinct unordered-cherry inputs, canonical equality, common first-separation decoding and block/total inequalities on actual DAGs, including parallel source arcs. Its JSON records coverage. `dag_audit.py` checks inherited port semantics and local gadgets. Earlier rational weighted checks remain supplementary. Finite tests do not replace uniform proofs.

`unweighted_reduction.py` exposes the distinct-set construction and an explicit canonical DAG through a JSON CLI and the `construct` library function. Its saved four-arc example removes one isolated vertex and retains a parallel arc, producing 36 distinct triplets on 13 taxa. The independent switching/LCA scorer verifies the emitted DAG displays 35 input triplets, matching `8×4+3`. This example check is separate from the broad saved audits and does not use port semantics.
