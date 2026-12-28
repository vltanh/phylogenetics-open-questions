# Depth-dependent Fitch safety radii

Herbst, Li and Steel asked how far an exponential discount on substitutions can decrease with depth while preserving a positive budget for correct root reconstruction. The critical base is $g=(\sqrt5-1)/2$. This project gives the full answer for arbitrary nonnegative costs $w_d$, allowing isolated underweighted depths, oscillations and nonexponential schedules. [Paper](paper.pdf) · [LaTeX source](paper.tex) · [Original question](https://doi.org/10.1007/s00285-019-01330-x)

A positive uniform budget exists exactly when $m=\inf_{d\ge1}w_d/g^d>0$. Let $U$ be the minimum failure cost in the sense of an infimum over all finite histories, and let $E$ be the corresponding cost of excluding the true root state from the Fitch set. The sharp comparisons are $gm\le U\le2g^2m$ and $m\le E\le2gm$. On trees of bounded height, a depth-by-depth recurrence computes both exact thresholds in linear time and constant auxiliary space.

## Mathematical results and Lean proofs

| Result | Declarations |
|---|---|
| The smallest geometric base for a positive uniqueness budget is $g$. | `geometric_threshold` in [LayerAttainment.lean](LayerAttainment.lean), for every $0\le q\le1$, uses the exact absolute-depth cost in the manuscript. |
| Every schedule of finite nonnegative weights satisfies the four comparison inequalities. | `sharp_comparisons` in [SharpBounds.lean](SharpBounds.lean) works with the infima over literal binary histories. `uniform_budgets` proves both equivalences to a positive envelope. `positive_radius_iff` and `positive_membership_iff` in [DepthDiscounts.lean](DepthDiscounts.lean) characterize both uniform budgets. |
| All four constants are attained with envelope one. | `geometric_attainment` proves both lower equalities. `upper_attainment` proves the uniqueness upper equality for a cheap second level and the exclusion upper equality for a cheap first level. |
| All single-generation counts are sharp. | `single_layer_lower` covers every alphabet and any tree shape, and `witness_layers` and `witness_messages` certify the explicit matching binary histories. |
| The bounded-height minima, their decreasing limits, and alphabet invariance hold for actual histories. | `horizon_exact`, `answer_antitone`, `horizon_limit` and `radius_alphabet` in [Horizons.lean](Horizons.lean). The padding construction preserves the Fitch message, root state and cost. |

The recurrence uses two values per depth and takes $O(D)$ additions and comparisons for a horizon of $D$. This operation count is given in the paper. The imported critical geometric estimates and fixed-tree optimizer are in the [companion Fitch project](../herbst2019.2-fitch-ancestral-reconstruction/).

## Reproduction

~~~sh
lake exe cache get
lake build
python3 verify.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The checker compares both quantities with independent optimization over full Fitch sets on 1,089 schedule/alphabet combinations and tests the single-generation thresholds through depth 30.
