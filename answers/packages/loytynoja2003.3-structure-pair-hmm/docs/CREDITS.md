# Credits and formal scope

Ari Löytynoja and Michel C. Milinkovitch posed the extension. Jeffrey L. Thorne, Nick Goldman and David T. Jones developed structure-specific phylogenetic likelihoods for fixed alignments. Jimin Pei and Nick V. Grishin developed MUMMALS. Joseph Felsenstein and Gary A. Churchill used the persistence-and-redraw transition in a hidden rate chain. The-Anh Vu-Le directed the draft, with proof, software and Lean assistance from OpenAI Codex.

| Lean declaration | Formal claim |
| --- | --- |
| `match_total` and `match_marginal` | The joint match law has unit mass and, under stationarity, the selected child marginal equals the class background. |
| `forward_reset` and `backward_reset` | The dense class contractions equal the persistence-and-redraw formulas. |
| `viterbi_reset` | The dense maximum equals the maximum of the diagonal and common redraw candidates. |
| `grid_equivalent` | The factorized and dense forward grids agree at every fuel and state. |
| `path_sum_exact` | The terminating forward grid equals the weighted sum over explicit paths, including pairs with an empty child. |

The manuscript gives full backward and Viterbi recurrences, traceback, runtime and the guide-stage interpretation. The text distinguishes the fitted match emissions of MUMMALS from the model with class-specific gap backgrounds.
