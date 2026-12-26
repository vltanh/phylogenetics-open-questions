# Conditional Colless variance on a partially resolved phylogeny

Catalogue question fischer2023-balance.23 asks for the finite variance of the original Colless index under PDA, the uniform law on rooted binary trees on a fixed set of labelled taxa. The existing [unconditional derivation](../fischer2023-balance.22-pda-colless/paper.pdf) gives a size-grouped finite binomial sum. This project conditions on any compatible set of clades and computes both the mean and variance of the binary-tree score across the remaining resolutions. A star recovers the original question. [Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Source problem](https://treebalance.wordpress.com/colless-index/)

At each unresolved vertex, regard its child clades as distinguishable blocks weighted by their numbers of taxa. Their binary resolutions are independent across vertices. The variance is a sum of nonnegative terms over subsets of each vertex’s children. Each term is the probability that the subset forms a clade, multiplied by the local variance introduced when its root split is revealed. The formula takes O(Σᵥ 3ᵈᵛ) arithmetic operations, where dᵥ is the number of children at vertex v.

**The conditional variance is zero exactly when every unresolved vertex has three equally sized child clades.** For example, a six-taxon tree with a single required four-taxon clade has 45 binary refinements. Their exact mean is 116/15 and their variance is 1574/225.

## Verification

[ConditionalColless.lean](ConditionalColless.lean) uses genuine rooted binary trees. Each split is oriented by putting its least label in the left child, so each unordered labelled topology has one representative. The principal declarations in `ConditionalColless` are:

| Theorem | What it proves |
| --- | --- |
| `refinementEquiv`, `realizes` | A bijection between the recursive outcome space and labelled trees satisfying the input clade constraints, with equality of the sampled and ordinary weighted Colless scores. |
| `conditional_variance` | The exact variance under the uniform law on these compatible topologies equals the sum of recursive split corrections divided by the number of refinements. |
| `mass_node`, `mean_node`, `correction_nonnegative` | Counts, means and the nonnegative total correction propagate from the child spaces. |
| `independent_components` | Independent local scores have additive means and variances, with an optional fixed ancestral split toll. |
| `variance_zero_iff`, `ternary_equal_iff` | Zero variance characterizes constant score on a nonempty outcome space. The three positive child weights give constant score precisely when they agree. |
| `ordinary_variance` | The original explicit finite binomial-sum formula in the uniform labelled model, imported from the sibling package [fischer2023-balance.22-pda-colless](../fischer2023-balance.22-pda-colless). |

The formal statement answering the original question fischer2023-balance.23 is `ordinary_variance`, the exact finite variance of the original index on uniformly sampled rooted binary trees with fixed distinct labels. Two further modules verify the faster subset formula of Theorem 1 in its local resolution coordinates. [Clade coefficients and local moments](SubsetVariance.lean) · [Hierarchy moments](HierarchyMoments.lean)

| Declaration in `ConditionalColless.Subsets` | Hypotheses and conclusion |
| --- | --- |
| `mass_state` | For every nonempty finite child set and arbitrary natural weights, the size of the uniform unordered labelled resolution space is the odd double factorial $N_d$. |
| `subset_mean`, `subset_variance` | On every such child set, the mean and variance of the genuine weighted labelled PDA model equal the subset sums. The coefficient of each local split is $N_{d-s+1}N_aN_b/N_d$, where the two daughter subsets have sizes $a,b$ and $s=a+b$. The proof contracts a fixed subset to one distinguished leaf. |
| `explicit_hierarchy_moments` | For any finite list of nonempty weighted child sets, the uniform sample consists of one labelled binary resolution per vertex. The mean and variance of the sum of their weighted Colless scores equal both explicit expressions in Theorem 1. The right sides contain only child sets, weights and rational arithmetic. |

For arbitrary compatible clade families on nonempty sets of taxa, `Grafting.globalEquiv` and `globalEquiv_score` give the score-preserving bijection from local resolutions to global trees. Theorems `compatible_hierarchy_moments` and `compatible_hierarchy_count` consequently give the conditional mean, variance, and number of refinements of the original input. [Grafting and contraction](Grafting.lean) · [Repeated grafts](GlobalHierarchy.lean) · [Compatible clade families](CompatibleClades.lean)

Theorem `Grafting.ordinary_immediate_variance_zero` classifies the deterministic hierarchies directly on their immediate child clades. The local representatives have the actual clades’ leaf counts. Theorem `Grafting.hierarchy_probability` gives the probability of displaying the entire hierarchy. [Child-clade identification](HierarchyChildren.lean) · [Zero-variance criterion](ImmediateVariance.lean) If a vertex has degree $d\ge4$, total child weight $W$, and second-smallest child weight $b$, `paired_rotation_bound` gives the lower bound $(W-b)^2/[2(2d-3)(2d-5)]$ on its contribution. Theorems `splitCandidates_eq` and `hierarchy_work_le` count the subset/split pairs, and `tableSize` counts the subset indices. [Rotation witnesses](RotationSpread.lean) · [Quantitative bound](PairedRotations.lean) · [Local variance classification](TripleVariance.lean) · [Global lower bound](HierarchyVariance.lean) · [Operation count](WorkBounds.lean)

The separate Python checker compares the fast subset sum to enumeration of the full labelled universe restricted to every possible hierarchy. It checks counts and both moments exactly. At eight taxa alone it tests 135,135 trees and 660,032 clade families.

## Reproduction

The project uses Lean 4.19.0 and the sibling fischer2023-balance.22-pda-colless package. From this directory run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify.py --max-leaves 8
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The checker uses the Python standard library and defaults to seven taxa. The function `conditional(n, clades)` accepts clades as bit masks of labels 0 through n−1. It returns the refinement count, exact mean and exact variance. For example, `conditional(6, [15])` specifies that taxa 0, 1, 2 and 3 form a clade.
