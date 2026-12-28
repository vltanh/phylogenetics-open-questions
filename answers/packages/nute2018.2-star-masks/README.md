# Which coverage patterns preserve STAR?

For at least five species and exchangeable retention, ordinary available-pair STAR is universally consistent with NJ or UPGMA for the unrooted tree exactly when complete loci occur with positive probability and incomplete loci almost surely retain at most two taxa. The draft characterizes weighted depth rules for rooted UPGMA and gives an exact correction for arbitrary masks independent of the genealogy.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Journal question](../../../questions/nute2018.2.json) · [Independent deletion](../nute2018.2-star-deletion/README.md)

## Coverage and weighting

Use one lineage per species and correctly rooted gene trees. Masks are independent of the genealogy. Exchangeable retention means the retained set is uniform given its size. Under independent common retention, incomplete observations with at least three taxa have positive probability whenever the species count exceeds three. Theorem 2 gives the unrooted failure at each size from five onward.

Theorem 1 characterizes size-based additive rules with positive expected singleton contribution for rooted UPGMA. Theorem 3 allows general masks. For each pair use a fixed root number and subtract the corrected contribution (2) for every observed side branch. Its denominators are inclusion probabilities conditional on observing the pair. The correction needs positive probability of observing a complete locus. Theorem 4 bounds weights on complete loci. The triple method in Section 5 needs only triple coverage and uses a different statistic.

## Reproduction

Run `python3 -B check.py` using the standard library with assertions enabled. The [checks](check.py) use exact rational masks, compare complete-mask weights with the bound and verify the strict growth witness. They reconstruct clades from exact triple classifications on small binary trees.

## Proof map

Lean proves the alternating contrast and coverage identities, the exact correction, its uniqueness among visible-block functions, the sharp complete-observation bound and the equations for attainment. It checks strict block growth, recovery inequalities and the threshold count given its membership hypotheses. The paper and companion derive the coalescent, population and topology arguments. The enumeration is separate.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/MaskSTAR/Solution.lean). The [Challenge](lean/palomar/MaskSTAR/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `MaskSTARChallenge` | Manuscript or source |
|---|---|
| `cancel` | Section 3, alternating contrasts |
| `targetAlt` | Section 3, alternating contrasts |
| `hidden` | Section 3, alternating contrasts |
| `maskAlt` | Section 3, alternating contrasts |
| `complete` | Section 3, alternating contrasts |
| `positive` | Section 3, mask correction and uniqueness |
| `sumVisible` | Section 3, mask correction and uniqueness |
| `inversion` | Section 3, mask correction and uniqueness |
| `unbiased` | Section 3, mask correction and uniqueness |
| `fullIff` | Section 3, mask correction and uniqueness |
| `uniqueness` | Section 3, mask correction and uniqueness |
| `strictGrowth` | Section 2, exchangeable coverage |
| `onlyExtremes` | Section 2, exchangeable coverage |
| `missingWitness` | Section 2, exchangeable coverage |
| `nonflat` | Section 2, exchangeable coverage |
| `burden` | Section 4, complete-observation bound |
| `budgetSharp` | Section 4, complete-observation bound |
| `inject` | Sections 3 and 4, injectivity and attaining equations |
| `fit` | Sections 3 and 4, injectivity and attaining equations |
| `clade` | Section 5, triple count |
| `sideGap` | Section 2, join inequalities |
| `unrootedGap` | Section 2, join inequalities |
| `mergeGap` | Section 2, join inequalities |
| `weighted` | Section 2, join inequalities |
| `threshold` | Section 5, sister probabilities |
