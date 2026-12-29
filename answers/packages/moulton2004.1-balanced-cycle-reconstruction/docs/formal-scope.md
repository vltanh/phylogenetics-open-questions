# Exact formal scope

Canonical definitions: `lean/BalancedCycles/Defs.lean`.

The tree is a recursively constructed rooted binary tree; its leaves are literal labels, required distinct by `Tree.Good`. Every node carries a stem parameter, with the root stem harmless under total charge zero. `pairCorr` multiplies parameters of exactly the cuts separating its two arguments. `flow` multiplies parameters of exactly the nonzero-charge cuts. `Cover` is a list of cyclic label words; `Covers` requires that its flattening be a permutation of the actual tree leaf list. `Balanced` checks the group sum in every cycle. `score` multiplies literal pair coordinates over the cycles' arcs.

| Paper statement | Lean source theorem | Meaning |
|---|---|---|
| Cut lower bound | `balanced_cover_cut_lower` | Every balanced cover of the actual leaves crosses an active edge at least twice |
| Constructive realization | `route_realizes` | The recursive tree algorithm returns balanced cycles covering all leaves and has exactly the required zero/two crossings |
| Product expansion | `score_edge_expansion` | The literal pair-product score equals the edge product with traversal multiplicities |
| Upper bound | `score_le_flow_sq` | Every balanced cover score is at most the squared edge-flow coordinate |
| Attainment | `routed_score` | The constructed cover attains the squared coordinate |
| Maximum reconstruction | `balanced_cycle_reconstruction` | The squared coordinate is the greatest attainable balanced-cover score |
| Stability | `tree_stability` | Pairwise perturbation controls the coordinate for the two actual trees; the construction supplies the realizing-cover hypotheses |

The construction proof is not replaced by an existence assumption. It proceeds through elementary Boolean-word crossing identities. `Stability.lean` isolates a quantitative algebra lemma; the tree theorem must be read with `StabilityTree.lean`, which supplies its hypotheses from the concrete model.

Interpretation boundaries are disclosed in the manuscript: the standard Fourier diagonalization equates `flow` with a probability model's Fourier coordinate; binary refinement and leaf attachment identify the tree syntax with conventional semilabelled trees; the permutation/cyclic-word equivalence is finite combinatorial background. These are not added Lean axioms. The algorithm operation count, supplementary Fourier-inversion discussion and star-family sharpness calculation are mathematical supplementary analysis, not hidden additional formal targets.

 The Challenge contains intentional specification holes and imports only Mathlib. Its copied definitions match the canonical source. The Solution imports the proof library and states the same target headers.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
