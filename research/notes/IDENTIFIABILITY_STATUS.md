# Parallel identifiability research

Research date: November 29, 2026. [PR #16](https://github.com/vltanh/phylogenetics-open-questions/pull/16).

## Priority and outcomes

The initial allocation favored the 2010 filtered-model problem, the 2011 clade-length conjecture, and the 2012 network question: longstanding questions with concrete algebraic or combinatorial routes. The clade-length approach required a larger stochastic-model bridge, so its established reductions and remaining obligations were recorded while effort moved to the six-taxon exception. The continuation strengthened the filtered result from double-equal cherries to the entire positive exceptional union, and the network result from specified inheritance to certified joint recovery.

| Question | Result in this branch | Scope still open |
| --- | --- | --- |
| [allman2018-splits.3](../../drafts/allman2018-splits.3-six-taxon-root/) | Nine-split linear root test for every positive finite resolving edge; exact score gaps, a positive margin, and an empirical error certificate. | General numerical branch-length recovery is separate. |
| [allman2010.3](../../drafts/allman2010.3-filtered-five-taxon-fibres/variants/allman2010.3-filtered-binary-identifiability/) | Complete classification on the positive finite continuous-time exceptional union: every fiber is a singleton or an explicitly parameterized nonempty open interval. Exact rational inversion and interval bounds; comparison with all positive seven-edge competitors on the known topology. | Signed discrete-time parameters modulo hidden-state permutations; separately imposed clock constraints; boundary parameters and unknown topology. |
| [willson2012.1](../../drafts/willson2012.1-hybrid-indegree/) | Arbitrary-degree length recovery with specified positive inheritance; joint recovery of unknown inheritance and lengths from an observable rank certificate; a structural guarantee from exclusive positive private forks on every parent branch. | General unknown-inheritance recovery outside these sufficient conditions; unobserved roots, unknown graphs, and unrestricted incoming hybrid lengths. |
| [allman2011-clades.4](../../drafts/allman2011-clades.4-branch-length-recovery/variants/allman2011-clades.4-branch-lengths/RESEARCH_STATUS.md) | Recorded the failed marginalization shortcut and an all-topology boundary-Jacobian plan, with quantitative inverse and observable-certificate objectives. | The actual multispecies-coalescent model bridge and the branch-length conjecture remain open. The boundary Lean file is an unverified research checkpoint, excluded from the three submission packages. |

### Filtered-model classification

Write the seven edge fidelities as `(a,b,c,d,e,u,v)`, all in `(0,1)`. On `a=b`, the parameters are identifiable exactly when
`d ≠ e` and `a*u*(1+c²) ≠ c*(1+a²)`. The other cherry orientation follows by reflection. Singular fibers have an exact rational-coordinate parameterization; ten strict affine inequalities give the complete open parameter interval. The command-line inverse returns either exact fidelity squares, the full interval with a certified witness, or an empty-fiber verdict for inconsistent input.

This settles the source's existence question about actual nonidentifiability and classifies its positive continuous-time exceptional locus. The source also admits signed discrete-time fidelities and hidden-state permutations. The catalogue therefore keeps `partial` and records the precise completed scope.

### Joint network recovery

For each hybrid, observed covariance contrasts with external normal witnesses yield a linear system for its parent probabilities. A nonzero observed determinant gives an explicit inverse and hence all edge lengths. The private-fork theorem proves this rank condition from graph hypotheses and positive incoming fork lengths, using positive definiteness of the actual displayed-tree covariance. Degrees and interactions are unrestricted subject to those hypotheses. Rank failure alone is not a nonidentifiability verdict. The supplied exact-rational program returns recovered parameters, determinant certificates, and a forward residual.

## Verification

All three Lean developments and their independent Challenge/Solution modules compile with the pinned toolchain. **All 31 submitted theorem statements pass clean sandboxed Palomar comparison, Lean's default kernel, and the independent Nanoda kernel.** Axiom audits permit only `propext`, `Classical.choice`, and `Quot.sound`.

| Package | Accepted Palomar targets | Verified source and CI job | Detailed record |
| --- | ---: | --- | --- |
| Six-taxon root | 11 | [935c653 / 141398249491](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46279509017/job/141398249491) | [Verification](../../drafts/allman2018-splits.3-six-taxon-root/checks/VERIFICATION.md) |
| Filtered binary model | 12 | [df4f03c / 141408100739](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46282649924/job/141408100739) | [Verification](../../drafts/allman2010.3-filtered-five-taxon-fibres/variants/allman2010.3-filtered-binary-identifiability/checks/VERIFICATION.md) |
| Arbitrary-degree network | 8 | [935c653 / 141398249448](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46279509017/job/141398249448) | [Verification](../../drafts/willson2012.1-hybrid-indegree/checks/VERIFICATION.md) |

Each record identifies its exact accepted source. Later documentation and PDF edits preserve the accepted mathematical sources, theorem types, comparator settings, and dependency pins. The workflow skips unchanged packages; those skipped jobs are not cited as fresh proof verification.

Independent exact checks cover 25 six-taxon split polynomials via backward Kolmogorov equations; the filtered model's 243 double-equal examples and 192 unique inversions in both orientations, singular fibers and interval boundaries; and network recovery for indegrees 2 through 30 and interacting hybrids. These checks support the implementations without replacing the universal proofs.

Each completed result has its own manuscript and PDF, Lean project, independent Palomar Challenge/Solution definitions and theorem types, provenance metadata, axiom audit, and executable checks. All three have command-line recovery implementations. The two expanded manuscripts have been rendered and visually reviewed in full. Within the submitted packages, deliberate proof placeholders occur only in the independent Challenge files. The clade-length research checkpoint is not part of a claimed verified package.

## Model boundaries and review

- The six-taxon Lean model directly defines the finite pair-merger experiment, its pure-death transition table, and cyclic relabellings. The manuscript explains the standard connection to the continuous-time multispecies coalescent; no general stochastic-process formalization is claimed.
- The filtered model uses a uniform root and symmetric binary transitions with fidelities strictly between zero and one. It conditions on parsimony-informative sites and pools complementary patterns losslessly. Numerical equality is literal on this positive domain.
- The network theorems fix the rooted normal graph, observe the root and taxa, and set incoming hybrid lengths to zero. They include the finite displayed-tree expectation bridge. The supplementary star fiber theorem uses its explicit algebraic observation map; its embedding into the general graph type is not formalized.

These are AI-assisted research drafts without a claim of external mathematical review or exhaustive novelty verification. The catalogue records one `claimed` closure and two `partial` results. The Palomar packages are prepared; no registry submission or merge has been made.
