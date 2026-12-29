# Hardness of minimum deep coalescence with complete gene trees

**Draft resolution of `zhang2011.1`.** Minimum deep coalescence is NP-complete in decision form for an unweighted set of distinct complete single-copy genes. It is also NP-complete for a single complete gene with equal multiplicity at every taxon. Both results use rooted binary trees.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Profile generator](single.py) · [Checks](check.py) · [Lean statements](lean/palomar/CompleteMDC/Solution.lean)

## Construction

[Zhang, Sections 2.1, 2.4, 4 and 5](https://doi.org/10.1109/TCBB.2011.83) defines the score by LCA reconciliation and asks about identical taxon sets. The hardness source is [binary data arrangement, Definition 2 and Theorems 3 and 26](https://arxiv.org/pdf/1512.08404).

For single-copy genes a family of matched quartets forces the species tree to split a guest set from an auxiliary set and to balance both sides recursively. The remaining genes encode the distances of guest edges. The number of genes grows polynomially with the guest size. For equal multiplicities a complete base tree supports a spine of cherries and singleton grafts. A single gene with unique labels admits cost zero. The [score-budget kernel](../zhang2011.3-mdc-kernel/README.md) treats complete single-copy profiles with small total score.

## Reproduction

```sh
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

Use Python 3.10 or later. The checks compare reconciliation paths with clade scores, test the incidence and cyclic ordering formulas, and enumerate small simple graphs and candidate species trees for the single-gene reduction. The generator streams nested binary tuples. A full background has order $n^9$ genes. The following example inspects the beginning of the stream for a guest with one edge.

```python
from single import profile, threshold

genes = profile(1024, [(2, 7)])
edge_gene = next(genes)
first_background_gene = next(genes)
budget = threshold(1024, 1, 2)
```

## Verification

Lean proves the conditional threshold equivalences for the binary trees, including the lineage counts, rotation bound, clade inequalities, shape gap, edge scores and balanced graft identity. The manuscript establishes the sampling and labelling hypotheses, the identification with path reconciliation, the host correspondence and the complexity reduction.

[Challenge](lean/palomar/CompleteMDC/Challenge.lean) contains statement placeholders for the [comparator](lean/palomar/CompleteMDC/comparator.json). The axiom audit covers the library and Solution.

| Declaration in `CompleteMDCChallenge` | Manuscript |
|---|---|
| `positive` | Section 4, monotonicity |
| `slopeBound` | Section 4, first derivative estimate |
| `entropyBound` | Section 4, entropy bound |
| `lower` | Section 4, logarithm bound |
| `scale` | Section 4, rescaling the series |
| `difference` | Section 4, entropy identity |
| `localCost` | Section 4, fork identity |
| `globalScale` | Section 4, normalized lower bound |
| `powers` | Section 4, polynomial coefficients |
| `gapMono` | Section 4, monotonicity of the gap |
| `certificate` | Section 4, polynomial certificate |
| `small` | Section 4, small clades |
| `gapOne` | Section 4, integral imbalance |
| `smallPenalty` | Section 4, small child penalty |
| `largePenalty` | Section 4, large child penalty |
| `sameSize` | Section 4, equal sizes |
| `obstacle` | Section 4, ordered fork |
| `split` | Section 4, arbitrary fork |
| `leaves` | Section 4, nonempty trees |
| `rigidity` | Section 4, telescoping and gap |
| `optimal` | Section 4, equality case |
| `perfect` | Section 4, equal splitting |
| `perfectCost` | Section 4, perfect mean cost |
| `triangular` | Section 3, ordered endpoints |
| `rotation` | Section 3, run bound |
| `draw` | Section 3, conditional fraction |
| `sample` | Section 3, initial draws |
| `prefixBound` | Section 3, prefix bound |
| `blockCounts` | Section 3, within-unit counts |
| `quartetBound` | Section 3, quartet estimate |
| `aggregate` | Section 3, averaging |
| `mixture` | Section 3, mean reward |
| `cladeData` | Section 3, clade bound including pure clades |
| `inside` | Section 1, contained subtree |
| `count` | Section 1, component count |
| `visible` | Section 1, positive coverage |
| `extra` | Section 1, extra lineages |
| `perEdge` | Section 1, edge average |
| `profile` | Section 1, profile sum |
| `pathLengths` | Section 1, total leaf depth |
| `crossings` | Section 5, spine extension |
| `edgeEq` | Section 5, edge sums |
| `signal` | Section 5, edge caterpillar |
| `cardinality` | Section 3, background size |
| `dominate` | Section 5, margin dominates signal |
| `decideProfile` | Section 5, profile threshold |
| `height` | Section 6, height on a perfect tree |
| `linearDepth` | Section 6, linear lower bound |
| `minimize` | Section 6, minimizer |
| `supportGrows` | Section 6, support under grafting |
| `addition` | Section 6, lineage addition |
| `graftScore` | Section 6, grafted score |
| `loads` | Section 6, sum over grafts |
| `cherry` | Section 6, cherry contribution |
| `balance` | Section 6, local multiplicities |
| `sumDepth` | Section 6, summed LCA depths |
| `combine` | Section 6, total load |
| `multiCopy` | Section 6, score identity |
| `ceiling` | Section 6, maximum external path length |
| `residual` | Section 6, base score |
| `budget` | Section 6, single-gene threshold |
| `graphScore` | Section 5, edge cost sum |
| `incidence` | Section 3, incidence to local data |
| `allData` | Section 3, all proper clades |
| `oneCopy` | Section 7, single-copy decision |
| `oneGene` | Section 7, single-gene decision |
