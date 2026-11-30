# Review record

November 29, 2026. AI-assisted draft; no human line-by-line review is claimed.

**Question status: Claimed. Formalization status: Partial.** This is a proposed mathematical answer to the original existential question, with the formal boundary recorded explicitly.

## Independent root review

The parent agent reviewed the finite rotation and component arguments, the anchored-word quotient, the distance identity and the complete manuscript. It independently reran `checks/verify.py` with matching totals.

Issues found and resolved:

- **Extra root variable:** rooting a full n-leaf tree gives n − 1 rotations and would overcount circular orders. The model now removes a distinguished leaf, uses exactly the n − 2 remaining internal vertices, and reuses an existing tag at the dummy root. `anchor_extension_check` proves this extra root changes only the word's cyclic starting point.
- **Unused variables:** the word-injectivity/count bridge now explicitly requires every variable to occur as a vertex tag. The graph algorithm chooses exactly the internal vertices, including isolated signed-graph vertices.
- **Forgotten fork vertices:** the four-token oracle proof now states why a token can never revisit a forgotten vertex and why a completed fork's root must remain frozen as an obstacle. Both soundness and completeness are given.
- **Formal scope:** the manuscript, README, coverage table and metadata distinguish the complete finite Lean targets from the handwritten DAG, embedding, runtime and family arguments. The graph theorem is not falsely marked as a Lean theorem.
- **Challenge independence:** copied definitions exclude proof-producing equivalence and normalization helpers that depend on library theorems. Only bare model definitions needed to state the selected targets are included.
- **Verification wording:** the family-test description does not claim an unrecorded full comparison of its two displayed topologies. It lists the actual degree/count/connectivity/order checks.
- **Prior work:** PC-tree/split circularity, Liu's two-tree layout work, classical DAG disjoint paths, positive-mixture facts and Rhodes et al.'s funnels are explicitly credited.

The root review found no substantive mathematical blocker after these repairs. A separate sibling agent reviewed the same five main proof modules and manuscript, found no mathematical or obvious source blocker, and checked the list APIs against primary documentation. Its clarification that the displayed tree must delete a unary ancestral root stem was incorporated by defining the minimal subtree spanning the labelled leaves.

## Deliberate limitations

No Lean compilation, executable axiom audit, Comparator/NanoDa run, Palomar submission, or proof-assistant acceptance is claimed. Ordinary `decide` in the finite rotation table is intended to produce an ordinary kernel proof term; its actual elaboration and resource use remain untested.

A source review cannot establish that every tactic elaborates against the pinned Mathlib release. The proposed network theorem also has remaining Lean graph interfaces, listed exactly in `COVERAGE.md`. The submission bundle is prepared for review, not represented as an already accepted formalization.

## Continuation: shared oracle and stronger bound

The transition rule was audited for all possible hidden query dependence. Its key includes the two ordered pairs, each pair's open/closed status via a sentinel, and every completed fork's frozen root. It contains no initial taxon labels, start-dependent forbidden set or witness history. All forgotten vertices have greater rank than every remaining active token, so they cannot constrain a future continuation. Thus the same memoized value is valid for every query reaching that state.

This gives **O(v⁴) total recognition**, with O(n²) LCA preprocessing and O(n⁴) constraint construction. The prototype uses a shared dictionary and explicit stack, and the revised exact checks pass. A full graph-to-Lean bridge remains a separate partial formalization task; no finite-model theorem was relabeled as that graph theorem.

## Completed independent review of the strengthened algorithm

The root agent independently reviewed the shared-state sufficiency and forgotten-rank invariant, explicit-stack transitions, O(n²) LCA recurrence in nested depth order, and deepest-two-LCAs branch extraction. It found no blocker and reran the complete revised suite with matching totals: 336 networks, 14,112 quartet queries, 86,579 shared states, 4,704 LCA-versus-path comparisons, 353,808 rotations, 801 orders, 140 obstructions and 48 family members. The additional 2,409-vertex example visited 1,207 states and passed.

No new Lean interfaces were closed during this continuation. The 22 targets and the Partial formalization status are unchanged; the strengthened O(v⁴) algorithm has the manuscript proof, executable checks and this completed independent review.
