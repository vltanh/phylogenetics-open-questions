# Quadratic sharpness for normalized quartet votes

[Paper](paper.pdf) · [LaTeX source](paper.tex)

The draft [Quartet consistency above the random-tree baseline](../chor2001.3-quartet-above-average/README.md) asks about its quadratic normalized-vote bound and the complete-input running time for quartet consistency above average. The paper settles the extremal size bound and records the open algorithmic part.

For each positive $j$, a normalized NO instance at target $k=2j+1$ has $6j+2$ taxa, $27j^2-6j$ unit votes and $18j^2-3j$ distinct active four-sets. Its optimum exceeds the baseline by exactly $2j$. The construction uses two common anchors and a balanced bipartition of the other taxa. The exact score on every tree depends only on the colour imbalances along its anchor path.

This proves that both the normalized vote count and the number of active supports of an infeasible instance can grow quadratically in $k$. The example has a short structured encoding. It gives no lower bound against alternative kernelizations and leaves the complete one-vote-per-four-set running-time exponent open.

## Verification

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify.py
~~~

[AnchorTrees.lean](AnchorTrees.lean) represents arbitrary binary trees rooted at the first anchor and proves that the quartet evaluator projects to the attachment order along the path to the second anchor. [RealizeRanks.lean](RealizeRanks.lean) constructs a valid binary tree for every surjection onto ordered attachment levels. [VoteFamily.lean](VoteFamily.lean) counts accepted individual unit requests and proves the sum-of-squares identity by classifying actual pairs.

| Main result | End-to-end Lean theorem |
|---|---|
| Every tree on arbitrary red and blue labels satisfies the score identity | [GeneralOptimum.lean](GeneralOptimum.lean), `general_tree_identity`. For every pair of colour counts and every valid tree, there exists a path decomposition with the asserted fiber counts and score. |
| Unrestricted optimum and maximizing trees | `exact_optimum` bounds every valid tree and produces an attaining valid tree for every $R,B$. `balanced_tree_iff` identifies all maximizers in the balanced case. |
| Sharp normalized NO family | [SharpFamily.lean](SharpFamily.lean), `sharp_family`. For each $j\ge1$ this proves exact vote and support counts, coverage, normalization, an upper bound for every valid tree, strict failure of the target, and existence of a valid tree attaining the optimum. |

[QuartetSharp.lean](QuartetSharp.lean) provides the partition and parameter arithmetic. The complete-input probabilistic comparison uses Hoeffding's inequality in the manuscript. [verify.py](verify.py) independently scores 79,029 tree/colour-count cases by four-point distances, checks every optimum through six nonanchor leaves, and checks 100 negative instances. Two runs of pdflatex rebuild the PDF.

[Original above-average draft](../chor2001.3-quartet-above-average/paper.pdf) · [Companion analysis of common-anchor votes](../chor2001.2-fixed-error-quartets/README.md)
