# When does STAR survive independent taxon deletion?

For each retention probability strictly between zero and one, a finite five-species tree defeats standard available-pair STAR with either neighbor joining or UPGMA, even with correct gene trees. This is the smallest unrooted failure. A draft characterizes consistency among fixed weights on the observed sizes of side branches and gives a correction with an explicit variance.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Conference question](../../../questions/nute2017.3.json) · [Journal question](../../../questions/nute2018.2.json)

## Available pairs

Use correctly rooted gene trees with one lineage per species. Restrict to the retained taxa and suppress unary vertices. For each observed pair, start at the retained count and subtract one per edge from the root to its common ancestor. Average over genes containing that pair. For independent retention with probability `p`, a side branch of full size `m` survives with probability `1-(1-p)^m`. This dependence on size causes the error.

For each edge on the restricted path let `k` be the observed leaf count of the other child at its upper endpoint. Subtract `1-((p-1)/p)^k` in place of one. The conditional expected contribution of every full side branch equals one. Negative weights occur for `p < 1/2` and the conditional variance per branch is `((1-p)/p)^m`. The classification in Theorem 1 assumes a fixed weight sequence for all tree sizes at the specified retention rate and positive weight at size one. It concerns this class of Type 2 summaries.

## Reproduction

Use Python with `sympy==1.14.0` for [verify.py](verify.py). The [six-taxon enumerator](check.py) uses the standard library. Run from this directory

```sh
python3 -B check.py
python3 -B verify.py
```

The programs check the four-lineage Kingman example, the symbolic five-taxon means, exact finite coalescent distributions, every relevant tie and equality with complete-data depths under correction. The [manuscript](docs/paper.pdf) gives the finite lengths and separates the rooted-depth argument from published counterexamples for other statistics.

## Proof map

Lean proves the binomial inversion, variance, weight sign, join identities, perturbation inequalities, the caterpillar support sum and quartet comparisons from aggregate inequalities, six-taxon arithmetic, false ultrametric ordering and strong law for available ratios. The manuscript supplies the tree and coalescent arguments, including the coupling, cherry classification, support hypotheses and use of the complete-data theorem. The enumerators are separate.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/SideSTAR/Solution.lean). The [Challenge](lean/palomar/SideSTAR/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `SideSTARChallenge` | Manuscript or source |
|---|---|
| `moment` | Section 2, expected contribution and inversion |
| `survival` | Section 2, expected contribution and inversion |
| `correction` | Section 2, expected contribution and inversion |
| `variance` | Section 2, expected contribution and inversion |
| `uniqueWeights` | Section 2, expected contribution and inversion |
| `weightSign` | Section 2, expected contribution and inversion |
| `scoreDiff` | Section 3, group means and cherry exclusions |
| `opposite` | Section 3, group means and cherry exclusions |
| `signSum` | Section 3, group means and cherry exclusions |
| `avgPos` | Section 3, group means and cherry exclusions |
| `reduction` | Section 3, group means and cherry exclusions |
| `averages` | Section 3, group means and cherry exclusions |
| `tripleMeans` | Section 3, group means and cherry exclusions |
| `high` | Section 3, group means and cherry exclusions |
| `low` | Section 3, group means and cherry exclusions |
| `interval` | Section 3, group means and cherry exclusions |
| `alternatives` | Sections 2 and 3, constant means or strict imbalance |
| `standardGap` | Section 4, quartet and five-taxon comparisons |
| `longEdge` | Section 4, quartet and five-taxon comparisons |
| `five` | Section 4, quartet and five-taxon comparisons |
| `quartet` | Section 4, quartet and five-taxon comparisons |
| `caterpillar` | Section 4, quartet and five-taxon comparisons |
| `split` | Section 4, quartet and five-taxon comparisons |
| `exchange` | Section 5, four-lineage radiation |
| `doubletons` | Section 5, four-lineage radiation |
| `errorBudget` | Section 5, four-lineage radiation |
| `available` | Section 2, empirical convergence |
| `strictLimit` | Section 2, empirical convergence |
| `falseTree` | Section 4, false ultrametric ordering |
