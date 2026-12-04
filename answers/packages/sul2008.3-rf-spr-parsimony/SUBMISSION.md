# Palomar draft package

Extract `submission.zip` into an independent directory. The project in `lean/` pins the toolchain, mathlib, and transitive dependencies. Challenge and Solution share the same statement interfaces. All seven proofs are unfinished. Lean and Comparator were deferred.

| Declaration in `RFSprChallenge` | Manuscript correspondence |
| --- | --- |
| `half_rf_shared_count` | Section 1, half-RF is the split count minus the shared split count |
| `rf_guide_replacement` | Section 3, equation (2), guide distance update by one split replacement |
| `attachment_radius_count` | Lemma 1, equal lost and added split counts along the attachment path |
| `attachment_minimum` | Section 2, equation (1), minimum over an attachment state of separable component costs |
| `nearest_improving_shell` | Theorem 2, nearest strictly improving shell and best score within it |
| `exact_trap_shells` | Theorem 3, exact whole-tree-space shell minima and a unique improvement |
| `trap_penalty_threshold` | Corollary 4, transition at the inverse of the maximal improving radius |

The exact trap theorem states weighted binary character parsimony, one leaf-SPR via restriction, and exact whole-tree-space shell minima. The attachment radius lemma uses the split counts furnished by the graph argument in the manuscript. The score assembly is stated as a conditional separable minimum, and search selection as finite shell minimization. The graph traversal, arithmetic complexity, and optional plateau rule remain in the manuscript and reference implementation.

[Lean toolchain](lean/lean-toolchain) · [Lake manifest](lean/lake-manifest.json) · [Comparator](lean/palomar/RFSpr/comparator.json) · [Palomar metadata](lean/palomar/RFSpr/formalization.yaml)
