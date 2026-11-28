# Conditional Colless variance on a partially resolved phylogeny

Catalogue Q288 asks for the finite variance of the original Colless index under PDA, the uniform law on rooted binary trees on a fixed set of labelled taxa. The existing [unconditional derivation](../q287-pda-colless/paper.pdf) gives a size-grouped finite binomial sum. This project conditions on any compatible set of clades and computes both the mean and variance of the binary-tree score across the remaining resolutions. A star recovers the original question. [Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Source problem](https://treebalance.wordpress.com/colless-index/)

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
| `ordinary_variance` | The original explicit finite binomial-sum formula in the uniform labelled model, imported from Q287. |

The formal statement answering Q288 is Theorem `ordinary_variance`. It is the exact finite variance of the original index on uniformly sampled rooted binary trees with fixed distinct labels. The conditional extension `conditional_variance` computes a recursive sum over the compatible labelled topologies. The faster subset sum in the draft is a separate formula.

The manuscript proves the factorization by polytomies, the double-factorial clade probabilities, their use in the faster subset sum, and the zero-variance criterion at arbitrary degree. The separate Python checker compares that subset sum to enumeration of the full labelled PDA universe restricted to each possible hierarchy. It checks counts and the first two moments exactly. The eight-taxon run tests 135,135 binary trees and 660,032 compatible clade families at order eight alone.

## Reproduction

The project uses Lean 4.19.0 and the sibling q287-pda-colless package. From this directory run

```sh
lake exe cache get
lake build
python3 verify.py --max-leaves 8
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The checker uses the Python standard library and defaults to seven taxa. The function `conditional(n, clades)` accepts clades as bit masks of labels 0 through n−1. It returns the refinement count, exact mean and exact variance. For example, `conditional(6, [15])` specifies that taxa 0, 1, 2 and 3 form a clade.
