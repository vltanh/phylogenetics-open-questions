# Bound local tree distortion on metrics joined at cut vertices

`abraham2007.1` · Section 1.3 (Related Work), p. 44. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/abraham2007/paper.pdf#page=3) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/abraham2007/questions.toml#L4)

Left open (with the $\varepsilon$-4PC results as a partial answer for $k = 4$): if any $k$ points of a metric space $(1 + \varepsilon)$-embed into a tree metric, does the whole $n$-point space embed into a tree metric with distortion $(1 + \varepsilon)^{O(\log_k n)}$, as Arora et al. showed for ultrametrics?

A draft on GitHub proves the proposed local-to-global distortion bound for metrics joined at single vertices when the pieces with more than $k$ points have bounded aspect ratio. For smaller pieces the local distortion bound itself suffices. An upper bound independent of aspect ratio for arbitrary metrics remains open.

## Results and evidence

- **Multiplicative tree distortion for one-point unions of small or bounded-spread pieces** (partial answer). The multiplicative local-to-global tree bound is obtained on one-point unions whose pieces larger than k have uniformly bounded aspect ratio. The unrestricted aspect-ratio-independent bound remains unresolved here. [Answer](../../../answers/answer--abraham2007.1-metric-blocks.json) · [Scope record](../../../relationships/abraham2007.1--answer--abraham2007.1-metric-blocks.json)

Proofs and source comparisons are in [abraham2007.1-metric-blocks/README.md](../../../answers/packages/abraham2007.1-metric-blocks/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 3.
