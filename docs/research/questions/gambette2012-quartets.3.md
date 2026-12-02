# Determine the quartet uniqueness threshold and level-two hardness

`gambette2012-quartets.3` · Section 8 (Open Problems), pp. 20–21. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/gambette2012-quartets/paper.pdf#page=20) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/gambette2012-quartets/questions.toml#L28)

Find, for each $k$, a dense quartet set consistent with a unique unrooted level-$k$ network, which could yield an NP-completeness proof of LEVEL-$k$ QUARTET CONSISTENCY for $k > 1$.

A draft on GitHub shows that a dense quartet set can force a unique network at levels zero and one. Under the source’s Definition 2, inserting a four-vertex blob with two attachment points preserves all displayed quartets, so uniqueness fails at every higher level. Requiring three incident bridges per blob gives a six-label level-two witness. The same anchors prove NP-completeness of level-two consistency for arbitrary positive quartet input; the dense-input complexity above level one remains open.

## Results and evidence

- **Unique quartet realization has a level threshold; six anchors force a reduced theta** (resolution). The requested family for all k cannot exist under Definition 2. This proves the exact threshold and supplies a level-two forcing gadget under the stricter three-bridge convention. [Answer](../../../answers/answer--gambette2012-quartets.3-level-two.json) · [Scope record](../../../relationships/gambette2012-quartets.3--answer--gambette2012-quartets.3-level-two.json)
- **Level-two quartet consistency is NP-complete on unrestricted input** (extension). Proves the proposed hardness consequence at $k=2$, even for a single-blob witness. The reduction does not assert hardness on dense input or for $k>2$. [Answer](../../../answers/answer--gambette2012-quartets.3-qcirc-hardness.json) · [Scope record](../../../relationships/gambette2012-quartets.3--answer--gambette2012-quartets.3-qcirc-hardness.json)

Proofs and source comparisons are in [gambette2012-quartets.3-level-two/README.md](../../../answers/packages/gambette2012-quartets.3-level-two/README.md).

## Executable checks

- [answers/packages/gambette2012-quartets.3-level-two/check.py](../../../answers/packages/gambette2012-quartets.3-level-two/check.py) returned success. 1860 six-label thetas, 9 insertions, 24 variable orders, 8 QCIRC tables passed

Source-page evidence for this comparison: quotation fragment found; verify full text. Physical PDF page(s): 20.
