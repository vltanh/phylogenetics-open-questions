# Sharp local bounds for parametric sequence alignment

[Draft paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

With independent weights for A, C, G and T matches, the maximum number of strictly optimal match-count summaries on length-$n$ DNA is $\Theta(n^{12/5})$ in every fixed open window of positive weight ratios. A single family of anagram pairs attains that order in every such window. For $d$ letters the exponent is $d(d-1)/(d+1)$. Unequal-letter columns and gaps earn zero. The conventional affine-gap model has a separate sharpness question.

The same sharp exponent holds for sum-of-pairs alignment of each fixed number of distinct, equal-length anagram rows. The lower bound persists uniformly up to $2^{c_d n}$ rows for a constant $c_d>0$, with every pairwise optimum simultaneously attainable. The optimal joint dependence on row length and row count remains open.

**When can blocks be optimized independently?** Insert the same intervening strings in both rows. They can enforce an exact sum of local weighted-LCS optima for every positive letter weighting precisely when, for each letter, the row with fewer copies of that letter never switches strictly from one side to the other across blocks. This includes every list of anagram pairs. For $m$ blocks of maximum length $s\ge2$, the optimal total length of guards that work universally is $\Theta(d(m-1)s)$, with absolute constants. Theorem 5 gives the characterization, Corollary 7 gives the guard-length bound, and Theorem 8 gives the alignment-region bound.

**Eight-base example.** The words `ATACTCGT` and `TAATCCTG` have optimum $w_A+w_C+\max(w_A,w_T)+\max(w_C,w_T)+\max(w_G,w_T)$. All eight regions meet every neighborhood of equal weights.

## Reproduce

With Lean 4.19.0, Python 3 and a LaTeX installation, run from this directory

```sh
lake build
python3 verify.py
python3 verify_direct_sum.py
pdflatex paper.tex
pdflatex paper.tex
```

| Result | Verification |
| --- | --- |
| Same-alphabet count necessity on assembled strings, common flank cancellation, heavy-letter deficit, crowded interval score bound, projection of tiles and the lower-bound witness | [DirectSum.lean](DirectSum.lean) |
| Exact four-weight score on the two eight-base words, including attainability and an upper bound for every common subsequence | [DNA.lean](DNA.lean), `eight_base_formula` |
| Exact score and maximizing subsequence for the dedicated-separator construction, strict chamber separation and integer change of variables | [Alignment.lean](Alignment.lean), [Reversal.lean](Reversal.lean), [Regions.lean](Regions.lean) |
| Dedicated fence split and exact tagged pair optimum | [Fence.lean](Fence.lean) |
| Universal guard existence, partition by anchors, full direct-sum and polytope identities, asymptotics and multiple-row assembly | Mathematical proofs in the [paper](paper.pdf) |
| Independent exhaustive eight-base enumeration, a DNA orientation guard, a binary guard certificate, and projected optima for eight distinct rows | [verify_direct_sum.py](verify_direct_sum.py) |
| Seven-region pooled-weight DNA example, four-row alignments, and 1,152 further two-block cases | [verify.py](verify.py) |
