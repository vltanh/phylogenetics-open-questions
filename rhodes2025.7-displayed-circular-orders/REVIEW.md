# Review record

November 29, 2026. AI-assisted draft; no human line-by-line review is claimed.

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
