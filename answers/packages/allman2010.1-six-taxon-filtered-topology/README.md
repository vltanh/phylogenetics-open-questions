# Six taxa suffice for topology identification from parsimony-informative patterns

**Question** [allman2010.1](../../../questions/allman2010.1.json) · **Scope** Partial.

A draft proof identifies every unrooted topology, including multifurcations, from six or more leaves under the positive nonsingular `GM_k` model for every `k ≥ 2`. This also covers the `M_k` submodel. On five leaves, two `M_2` models with strictly positive finite continuous-time edge lengths and different cherries give identical conditional pattern laws. Six is sharp for `k = 2` and for a bound that works uniformly across state counts. The five-leaf case at individual `k ≥ 3` remains open in this review.

[Manuscript PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Standalone Palomar source](submission/palomar-source.zip)

## Original question and prior work

Allman, Holder and Rhodes (2010), §2 and §3 p. 111, Theorem 4 and the immediately following paragraph, ask whether the threshold of eight leaves can be lowered for `GM_k` or `M_k`. Their trees allow multifurcations. Their models assume positive root probabilities and strictly positive nonsingular row-stochastic matrices, without a diagonal-dominance assumption. They condition on there being two states each appearing at least twice. Theorem 2 gives failure on four leaves. Theorem 4 and Appendix B, equation (2), recover quartets for eight or more leaves by fixing four other leaves and constructing weighted pendant and internal factors. The draft uses those factors with a different set of observable entries. [Published article](https://doi.org/10.1016/j.jtbi.2009.12.001) · [Author preprint](https://arxiv.org/abs/0905.4542)

Theorem 6.3.5 of Semple and Steel, *Phylogenetics* (2003), supplies the last step from the resolved quartet splits to the labeled tree. Theorem 6 of the 2010 article instead assumes a known topology and concerns numerical parameters. Searches of all PR states for `allman2010`, `five-taxon filtered`, `filtered models`, and `parsimony-informative` found PRs 10 and 16 and their integrated drafts for `allman2010.3`. Those compare numerical parameters on a *fixed* five-leaf tree. Their positive coordinate formulas guide the new search over two different trees. Searches in primary literature for filtered topology identification by taxon count or informative-pattern rank found the eight-leaf result and its related methodological papers. [PR 10](https://github.com/vltanh/phylogenetics-open-questions/pull/10) · [PR 16](https://github.com/vltanh/phylogenetics-open-questions/pull/16) · [Quartet determinacy as used in Semple and Steel's Corollary 3.5](https://www.math.canterbury.ac.nz/~c.semple/papers/SS04.pdf#page=8)

## Method and remaining case

For each candidate quartet split, fix two other leaves to distinct states `a,b`. Restrict the flattening to rows containing `a` and columns containing `b`. The whole rectangle is observable. Its rank is `k` for the true split and `2k−1` for an incorrect split. All three ranks are `k` on a star. The erroneous-split Schur complement has rank `k−1` because its middle factor is a weighted sum of positive covariance matrices with the constants as their common kernel.

On five leaves, fixing three entries of a binary pattern to `a,b,b` has an observed three-by-three candidate cherry submatrix over permutations of those three entries. That rank test can fail to distinguish a non-cherry when equal pendant matrices make two columns identical. The exact five-leaf binary collision is stronger than rank-test failure and shows that a general two-state topology result is impossible. For larger alphabets the informative patterns also include the multiplicity type `(2,2,1)`. The binary collision does not constrain those added data.

## Reproduction and draft Lean

Run `python checks/verify.py` to check the two positive models by a spin expansion and to recover the quartets of resolved and unresolved six- and seven-leaf examples from exact Markov-pruning probabilities. The checked certificates comprise 40 informative probabilities and 570 rectangle ranks. Run `python checks/reconstruct.py table.json` on a rational table with integer `taxa` and `states` and a `patterns` array of objects with a zero-based integer `pattern` and a rational-string `weight`. A common scaling of all weights is harmless. The returned quartet splits identify the unrooted topology under the theorem hypotheses.

The Lean model sums over finite assignments to every vertex and normalizes over exactly the informative patterns. Its parent representation of the tree fixes an internal root for computing the law. The conclusion is an unrooted vertex isomorphism preserving every leaf label. The three main theorem statements and their signatures are synchronized with Palomar. The first and second leaf orders and the squared fidelities of the collision are the concrete values in the paper.

| Draft proof body | Work remaining in Lean |
| --- | --- |
| `matched_rank` | Factor the rectangle and isolate an invertible square block. |
| `crossed_rank` | Reduce to the Schur complement and verify the common kernel. |
| `quartet_ranks` | Build the conditioned quartet path factors and deduce the rank. |
| `topology_recovery` | Choose two anchors for every quartet and formalize quartet determinacy. |
| `five_leaf_collision` | Verify the two tree isomorphism classes and evaluate the finite normalized weights. |

The library has five deliberate proof placeholders. The independent Challenge has the three expected target placeholders. Lean elaboration, kernel verification and Comparator execution are deferred. Lean is pinned to `v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with transitive dependencies in the manifest. The standalone source includes these pins and the three-target Comparator configuration.

## Credits

Elizabeth S. Allman, Mark T. Holder, and John A. Rhodes posed the question. The-Anh Vu-Le directed the Formal Phylogenetics research. OpenAI Codex derived the rank argument and collision and prepared the implementation, checks, TeX, and draft Lean sources. The use of the earlier fixed-tree product coordinates is credited to the package for `allman2010.3`.
