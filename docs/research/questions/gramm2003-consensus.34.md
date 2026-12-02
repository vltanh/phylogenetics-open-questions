# Decide genotype repair under restricted heterozygosity intersections

`gramm2003-consensus.34` · Section 10.1.2, p. 173. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/gramm2003-consensus/paper.pdf#page=187) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/gramm2003-consensus/questions.toml#L333)

Is Minimum Genotype Removal fixed-parameter tractable when parameterized by the number of allowed genotype removals?

A draft on GitHub gives a fixed-parameter algorithm in the row-deletion budget $k$ when any two unequal heterozygous-site supports intersect in at most one site. Four-row obstructions yield a search with at most $4^k$ leaves. The parameterized complexity for arbitrary support intersections remains open.

## Results and evidence

- **Genotype removal when distinct heterozygous supports intersect in at most one site** (partial answer). Fixed-parameter tractability in the deletion budget for matrices with at most one common heterozygous site per pair of unequal supports. Arbitrary matrices may have larger support intersections, and their parameterized complexity remains unresolved here. [Answer](../../../answers/answer--gramm2003-consensus.34-intersecting-supports.json) · [Scope record](../../../relationships/gramm2003-consensus.34--answer--gramm2003-consensus.34-intersecting-supports.json)

Proofs and source comparisons are in [gramm2003-consensus.34-intersecting-supports/README.md](../../../answers/packages/gramm2003-consensus.34-intersecting-supports/README.md).

## Executable checks

- [answers/packages/gramm2003-consensus.34-intersecting-supports/verify.py](../../../answers/packages/gramm2003-consensus.34-intersecting-supports/verify.py) returned success. 23203 matrix/budget/ancestor comparisons passed

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 187.
