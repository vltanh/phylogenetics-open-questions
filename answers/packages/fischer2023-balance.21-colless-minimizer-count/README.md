# Counting minimum-Colless tree shapes

Let $M(n)$ be the number of unordered, unlabelled rooted binary shapes with minimum Colless index at $n$ leaves. The published root-partition recurrence computes this sequence. Catalogue question fischer2023-balance.21 asks for a closed formula. [Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Coronado et al.](https://doi.org/10.1007/s00285-020-01488-9) · [Catalogue source](https://treebalance.wordpress.com/colless-index/)

For every $1\le s\le2^h$ the answer is

$$M(2^h+s)=\sum_{j=0}^{s-1} b_{s,j}\binom hj.$$

The coefficients are explicit functions of binary digit sums, with no tree counts on the right. The paper gives both a polynomial substitution and a finite sum over binary words. All coefficients are nonnegative integers. A coefficient is positive exactly when $s\le 2^j$ and $j<s$. At every feasible fixed offset $s\ge2$, the number of minimizers strictly increases as the base power of two doubles. Complementing the expanded cherry positions gives $M(2^h+s)=M(2^{h+1}-s)$. This permits evaluating the formula using the nearer endpoint of a dyadic interval.

At offsets two and three the counts are $h$ and $\binom h2$. At offset four the count is $\binom h2+\binom h3$. The integer difference table computes all coefficients at a given offset in $O(s^2\log(2s))$ integer arithmetic operations. For repeated queries at the same offset the coefficients can be reused.

## Using the formula

~~~python
from colless_counts import count, coefficients, dyadic_count, substitution_coefficients

assert count(12) == 4
assert coefficients(5) == (0, 0, 0, 3, 4)
assert coefficients(6) == substitution_coefficients(6)
assert dyadic_count(1000, 2) == 1000
~~~

[Integer and symbolic evaluators](colless_counts.py) · [Independent checker](verify.py)

## Paper and Lean correspondence

The formal count is the cardinality of a type of globally minimizing trees in the quotient by rooted shape isomorphism. The library checks arbitrary leaf counts and includes equality of the two formulas with that cardinality.

| Result | Declarations |
| --- | --- |
| Explicit formula and exact degree | minimizer_formula, markCoefficient_nat, markCoefficient_pos_iff and strict_offset_growth in [Solution.lean](Solution.lean); polynomial_coefficient_eq in [ClosedPolynomial.lean](ClosedPolynomial.lean) |
| Finite binomial and bit-word formula | minimizer_word_formula in [Solution.lean](Solution.lean); bestEquivVectors in [SlotWords.lean](SlotWords.lean) |
| All global minimizers and the mirror bijection | minimum_iff_band in [CollessBand.lean](CollessBand.lean); colless_minimizer_count and complement_min_equiv in [PlacementBridge.lean](PlacementBridge.lean) |
| Unordered pairs at equal daughter counts | bestEquivChildren and slotCount_step in [SlotCounts.lean](SlotCounts.lean); slotLaw in [SlotLaw.lean](SlotLaw.lean) |
| Degree and positive highest coefficient | count_degree and count_closed in [NewtonCounts.lean](NewtonCounts.lean); leading_coefficient_pos in [PositiveCoefficients.lean](PositiveCoefficients.lean) |
| Arithmetic ingredients and examples | merge_bound and half_exact in [DigitSum.lean](DigitSum.lean); countAt_correct and first_six_coefficients in [Examples.lean](Examples.lean) |

The paper states the operation count for the integer difference-table algorithm. The lean results splitList_spec, splitList_nodup and sparse_terms_bound identify the admissible pairs and bound their number. The theorem sparse_step proves that summing over this list gives the next exact count. [Split generator](SparseSplits.lean) · [Sparse recurrence](SparseEvaluation.lean) The independent Python implementation has been run against separate shape, optimization, and symbolic checks.

## Reproduction

This package uses Lean 4.19 and the tree definitions of the sibling package [fischer2021.2-sackin-depth-indices](../fischer2021.2-sackin-depth-indices). From this directory run

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The independent checks enumerate all 19,767 rooted full binary shapes with one to sixteen leaves, all mark patterns on sixteen slots, and all root splits through 257 leaves, with additional reflected sizes through 1,024. Symbolic substitution agrees with the fast coefficient algorithm for offsets one to fifteen.
