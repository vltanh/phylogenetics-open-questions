# Quadratic sharpness for normalized quartet votes

[Paper](paper.pdf) · [LaTeX source](paper.tex)

Catalogue Q198 asks about the quadratic normalized-vote bound and the complete-input running time for quartet consistency above average. The paper settles the extremal size bound and records the open algorithmic part.

For each positive $j$, a normalized NO instance at target $k=2j+1$ has $6j+2$ taxa, $27j^2-6j$ unit votes and $18j^2-3j$ distinct active four-sets. Its optimum exceeds the baseline by exactly $2j$. The construction uses two common anchors and a balanced bipartition of the other taxa. The exact score on every tree depends only on the colour imbalances along its anchor path.

This proves that both the normalized vote count and the number of active supports of an infeasible instance can grow quadratically in $k$. The example has a short structured encoding. It gives no lower bound against alternative kernelizations and leaves the complete one-vote-per-four-set running-time exponent open.

## Verification

~~~sh
lake exe cache get
lake build
python3 verify.py
~~~

[QuartetSharp.lean](QuartetSharp.lean) proves the arbitrary-partition score identity, equality characterization in the balanced case, general upper bound, surplus-class attaining construction, and quadratic family arithmetic. [verify.py](verify.py) independently scores 79,029 tree/colour-count cases by four-point distances, checks every optimum through six nonanchor leaves, and checks 100 negative instances. The tree-to-partition identification and complete-input probabilistic comparison are proved in the manuscript. Two runs of pdflatex rebuild the PDF.

[Original above-average draft](https://github.com/vltanh/random-notes/blob/8ff7e9c/quartet-above-average/paper.pdf) · [Companion analysis of common-anchor votes](../q012-fixed-error-quartets/README.md)
