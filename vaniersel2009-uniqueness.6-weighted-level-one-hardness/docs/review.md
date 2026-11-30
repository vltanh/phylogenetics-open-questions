# Fidelity and review record

## Mathematical core

- `Defs.lean` defines ports, the exact local triplet table, finite addresses, first-separation display, four anchors, two guards, actual weighted score, rank masks, and canonical codes. No field assumes a graph-extraction theorem or an objective inequality.
- `Ports.lean` proves local symmetry, repeated-port exclusions, four-to-seven scaffold completion, scaffold recognition, two-guard interval forcing, and the bottom-triplet order test. Option/Boolean case splits leave all side indices arbitrary natural numbers; they are not finite-size tests.
- `Decode.lean` derives the first supporting coordinate, proves that guarded variables cannot separate earlier, places them in the open anchor interval, and extracts a single rank respected by every good-endpoint data triplet.
- `Score.lean` proves the per-edge payment inequality, handles missing anchors, proves repair uniformly over all codes, and proves the exact score and distinct addresses of canonical codes.
- `Main.lean` supplies a finite maximum, explicit injective tie refinement, strict-order attainment, exact optimum, the `(17,1)` reduction bounds, the approximation transfer, and the constructive `17/18` guarantee.

The source graph is loopless and its weights are nonnegative. General formal exactness does not need the zero-diagonal hypothesis, but the graph-input interpretation does. The reversal/half-total bound does require zero diagonal. Weight arithmetic is rational throughout.

## Manual reviews

The originating agent checked all declarations and the paper's derivation. A separate agent reviewed the port/address argument and the objective arithmetic, and found no mathematical flaw in the initial seven-anchor version. That review requested an explicit tie-refinement bridge, which is now present. The supervising agent independently constructed and checked real DAG semantics, and suggested the four-anchor reduction subsequently proved in `four_scaffold_completion`. The separate reviewer then rechecked the four-anchor completion, its use in `Decode`, and all changed constants, finding no mathematical issue. The four-anchor version was also independently tested by graph enumeration.

These are source and mathematical reviews by AI agents. No human review is claimed. No Lean process, kernel check, Comparator, or NanoDa execution was run. Elaborator and tactic issues may remain until the first build; the absence of proof placeholders is not a successful compilation claim.

## Exact statement boundary

All Palomar target definitions are verbatim copies from the library. Target signatures are checked against both Solution and library. The standalone Challenge imports only Mathlib and contains intentional `sorry` targets. The submitted Solution and five proof modules contain no proof placeholders or introduced axioms.

The paper's **formal core** is the concrete GallCode theorem and its arithmetic corollaries, exactly as listed in its alignment table. The following external bridges are stated explicitly rather than being silently assumed in the Lean types:

1. The standard tree-of-galls decomposition encodes each binary level-one graph, preserving triplets by its local switching table. The manuscript spells out the encoding and independently checks small actual DAGs. The graph-to-code theorem is not formalized.
2. Canonical codes have an explicit graph expansion, given in the manuscript. Lean proves their addresses are distinct, their scaffold/guards hold, and their score is exact; the DAG datatype and expansion proof are not formalized.
3. APX-hardness of MAS, its bounded-degree variant, the Unique Games promise gap, and complexity-class definitions are external cited results. The source-target optimization identities and error inequalities are formalized; no Lean theorem claims an APX or UGC statement.
4. Polynomial runtimes and the standard global one-third approximation showing APX membership are proved or explained in prose, not encoded in a formal complexity framework.

Thus this is a complete mathematical draft with a precisely delimited Lean core, not a claim that every graph-theoretic background fact or cited complexity theorem has been formalized.

## Tests

`checks/dag_audit.py` uses concrete arcs, all reticulation switchings, and LCA-derived triplets independently of the formal predicate. The saved report records all graph representatives of the enumerated grammar with at most five taxa. `checks/verify.py` additionally tests the weighted construction, exact canonical score, repair, rank refinement, finite MAS optima, and approximation arithmetic using exact fractions. Its fixed seed is recorded in the JSON output. Finite checks cannot replace the unrestricted proofs.
