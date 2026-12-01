# Source review and fidelity record

**Status: manually source-reviewed Lean draft, uncompiled. Question-level status: Partial.** Review was performed by collaborating OpenAI Codex agents; no human endorsement is claimed.

## Mathematical checks

The reconstruction review checked literal raw suppression with integer multiplicities; degree-three inverse insertion; unique-parent and marked-edge transport through actual isomorphisms; exhaustive locations of an insertion edge; explicit graph switch identities; and extension/restriction of full isomorphisms. In particular, suppressing a triangle produces a parallel edge and is not silently simplified.

The nonbinary case uses the actual raw-card constructors. Equal target-card vertex counts rule out one suppressed and one retained parent. If both parents are retained, the other leaf's degree-three parent can reach degree at least four only when the new leaf is attached to it, forcing the forbidden coincident mark. No competitor insertion chart is assumed.

The generator bridge proves the finite-sum decoration identities, actual deletion witnesses, simplicity, and rigidity by repeated isomorphism descent. Its single-card alternative reuses the original parent name, preserving the **exact vertex set**. The formal conclusion is about simple graphs; connectedness and blob-contraction network membership are not present in the model.

The configuration review checked actual involutions and both inverse laws, primitive extraction of parent/stub choices from leaf mates, whole-vertex canonical relabelling, orientation bits, and distinct indexed marked edges. Exact fibre sizes and uniformity are conclusions. The finite marking bounds derive coordinate uniformity using actual permutations, including empty finite spaces. The orbit-transfer proof uses the actual orbit quotient and stabilizers of a group action.

## Source checks and limitations

The supplied synchronization script copies 22 target signatures exactly and recreates an independent Challenge from primitive definitions. Supporting coordinate proofs needed to define canonical edge representatives are copied, but the submitted reconstruction/count/probability proofs are absent from Challenge. Targets involving the proof-bearing constructed canonical-reduction map are kept in the library; independent targets instead use primitive-model bijection and cardinality statements. No assumed-correct reduction chart is substituted.

The source checker strips nested comments, rejects `sorry`, `admit`, and added `axiom` in the library and Solution, checks exact synchronization and toolchain pins, and confirms that only the expected Challenge targets contain holes. These are syntactic checks, not an elaboration result. Source inspection also checked the wrapper argument names and the explicit section parameters of generic finite-action targets.

The Lean version is `leanprover/lean4:v4.37.0-rc1`. Mathlib is pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Selected API names were checked against that source. **Lean compilation, elaboration, kernel checking, executed axiom auditing, and Comparator were not performed.** Further API or elaboration repairs may be required.

## Independent computation

`checks/verify.py` uses only Python's standard library and implements its own multiplicity-preserving graph operations and exact labelled-isomorphism search. It verifies an asymmetric cubic base, its three-vertex-connectivity, all ten pairs of five distinct leaf insertions, all 420 binary/direct-attachment candidates, five same-vertex-set single-card alternatives, and the four collision classes in the example.

It independently enumerates 945 pairings for three internal vertices and one leaf, and 135,135 pairings for four internal vertices and two leaves. The regular events have 810 and 38,880 members respectively. All 39,690 reduction/expansion round trips pass. The respective canonical-reduction fibres have sizes 54 and 2,592 over 15 reduced pairings, and the marked fibres have the predicted parent/stub factors. The machine-readable output is `checks/results.json`.

These computations are targeted diagnostics, not a finite-search substitute for the theorem or evidence for an asymptotic assertion.

## Paper fidelity

Every numbered result in the main paper is a finite graph, pairing, marking, or orbit statement with a source endpoint. Graph coordinates and card rules are explicit. The efficient-testing consequence uses cited bounded-valence isomorphism and is not a submitted algorithm implementation. Network admissibility for the cubic interpretation, the universal four-completion interpretation, and the almost-all application are separated from the submitted numbered results.

The asymptotic note lists the remaining graph-event/conditioning and network-action identifications. It does not promote a generic orbit limit or a hypothesis that good labelled networks are common into a proof of the original uniform-network question. No random-graph theorem is inserted as a Lean axiom.
