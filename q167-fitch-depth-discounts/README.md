# Depth-dependent Fitch safety radii

Herbst, Li and Steel asked how far an exponential discount on substitutions can decrease with depth while preserving a positive budget for correct root reconstruction. The critical base is $g=(\sqrt5-1)/2$. This project gives the full answer for arbitrary nonnegative costs $w_d$, allowing isolated underweighted depths, oscillations and nonexponential schedules. [Paper](paper.pdf) · [LaTeX source](paper.tex) · [Original question](https://doi.org/10.1007/s00285-019-01330-x)

A positive uniform budget exists exactly when $m=\inf_{d\ge1}w_d/g^d>0$. Let $U$ be the minimum failure cost in the sense of an infimum over all finite histories, and let $E$ be the corresponding cost of excluding the true root state from the Fitch set. The sharp comparisons are $gm\le U\le2g^2m$ and $m\le E\le2gm$. On trees of bounded height, a depth-by-depth recurrence computes both exact thresholds in linear time and constant auxiliary space.

[DepthDiscounts.lean](DepthDiscounts.lean) proves both equivalences on actual histories, the all-alphabet sufficiency bound, the two explicit Fibonacci witnesses, and the finite recurrence for complete trees. The manuscript proves the sharp four comparison factors and the reduction from bounded-height trees to complete trees. The imported critical geometric bounds and fixed-tree optimizer are in the [companion Fitch project](../q166-fitch-ancestral-reconstruction/).

~~~sh
lake exe cache get
lake build
python3 verify.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The checker compares both quantities with independent optimization over full Fitch sets on 1,089 schedule/alphabet combinations and tests the single-generation thresholds through depth 30.
