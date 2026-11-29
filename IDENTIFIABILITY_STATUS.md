# Parallel identifiability research

> **Continuation checkpoint — verification pending.** The previously accepted source is commit `45b6039e4aca54828fbd0bcd5f1a472f2f0f0be8`. New single-equal-cherry classification and unknown-inheritance network extensions are being checked. The verification records below describe the accepted baseline, not yet the reconstructed continuation source.


Research date: November 29, 2026. [PR #16](https://github.com/vltanh/phylogenetics-open-questions/pull/16).

## Priority and outcomes

The initial allocation favored the 2010 filtered-model problem, the 2011 clade-length conjecture, and the 2012 network question: longstanding questions with concrete algebraic or combinatorial routes. When the clade-length route required a substantially larger model bridge, that agent recorded the obstacle and moved to the 2018 six-taxon exception. The latter became the highest-impact candidate because a constant-size linear test addresses the full named exceptional family.

| Question | Result in this branch | Scope still open |
| --- | --- | --- |
| [allman2018-splits.3](allman2018-splits.3-six-taxon-root/) | Nine-split linear root test for every positive finite resolving edge; exact score gaps, a positive margin, and an empirical error certificate. | General numerical branch-length recovery is separate. |
| [allman2010.3](allman2010.3-filtered-binary-identifiability/) | Exact one-parameter fibers at every strictly positive double-equal-cherry point, including unrestricted positive competitors; explicit inverse coordinates and feasibility inequalities. | Exactly one equal cherry; identifiability within a fixed molecular-clock submodel. |
| [willson2012.1](willson2012.1-hybrid-indegree/) | Arbitrary hybrid indegree/outdegree recovery of normal-edge lengths when positive inheritance probabilities are known; an exact unknown-inheritance star obstruction. | The original general unknown-inheritance problem. |
| [allman2011-clades.4](allman2011-clades.4-branch-lengths/RESEARCH_STATUS.md) | Documented failure of a marginalization shortcut and a possible local-Jacobian route. | The clade-probability branch-length conjecture remains open. |

## Verification

All three Lean developments and their independent Challenge/Solution modules compile with the pinned toolchain. **All 21 submitted theorem statements pass clean sandboxed Palomar comparison, Lean's default kernel, and the independent Nanoda kernel.** The axiom audits permit only `propext`, `Classical.choice`, and `Quot.sound`.

| Package | Accepted Palomar targets | Verification record |
| --- | ---: | --- |
| Six-taxon root | 11 | [Source commit, successful CI job, and reproduction](allman2018-splits.3-six-taxon-root/checks/VERIFICATION.md) |
| Filtered binary model | 5 | [Source commit, successful CI job, and reproduction](allman2010.3-filtered-binary-identifiability/checks/VERIFICATION.md) |
| Arbitrary-degree network | 5 | [Source commit, successful CI job, and reproduction](willson2012.1-hybrid-indegree/checks/VERIFICATION.md) |

Each record identifies the exact verified source. Later documentation edits preserve the accepted mathematical sources, theorem types, comparator settings, and dependency pins. The catalogue uses `claimed` for the six-taxon closure and `partial` for the two restricted-scope results; none is described as peer reviewed.

The independent exact checks pass: 25 six-taxon split polynomials via backward Kolmogorov equations, filtered binary model identities over exact positive samples, and network recovery over exact arbitrary-indegree examples. These checks support the calculations but do not replace formal verification.

Each result has its own manuscript, Lean project, independent Palomar Challenge/Solution definitions and theorem types, axiom audit, and executable reproducibility checks. The root test and network recovery also have practical command-line implementations. Intentional `sorry` declarations occur only in independent Challenge files. The paper/Lean correspondence and model boundaries are documented in each package. This is AI-assisted work without a claim of external mathematical review or exhaustive novelty verification.

## Model boundaries

- The six-taxon Lean model directly defines the finite pair-merger experiment, its pure-death transition table, and the cyclic relabellings. The manuscript explains the standard connection to the continuous-time multispecies coalescent; no general stochastic-process formalization is claimed.
- The filtered model uses a uniform root and symmetric binary transition matrices, conditions on parsimony-informative sites, and pools complementary patterns losslessly.
- The network result fixes the graph and positive inheritance probabilities, observes the root and taxa, sets incoming hybrid-edge lengths to zero, and requires the stated normal/tree-child conditions. It includes a finite displayed-tree expectation bridge rather than assuming recovery identities as hypotheses.
