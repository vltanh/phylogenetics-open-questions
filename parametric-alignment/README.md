# Sharp local bounds for parametric sequence alignment

[Read the draft paper](paper.pdf) · [LaTeX source](paper.tex)

For every fixed dimension $d\ge2$, one family of equal-length, equal-composition sequence pairs on $d+1$ symbols realizes order $n^{d(d-1)/(d+1)}$ distinct strictly optimal match-count summaries in every fixed open window of positive weight ratios. This attains the general lattice-polytope upper bound. The three-parameter case uses DNA, with separate weights for A and C matches and one common weight for G and T matches. The exponent is 3/2.

The draft proves the same sharp exponent for sum-of-pairs alignment of any fixed number of distinct, equal-length, equal-composition sequences. It also gives a quantitative lower bound for shrinking parameter windows. Sharpness for the conventional mismatch, gap-length and gap-opening summary remains a separate problem.

## Reproduce

From this directory, with Lean 4.19.0 and Python 3, run

```sh
lake build
python3 verify.py
```

The project uses Lean's standard library. For the paper, run `pdflatex paper.tex` twice.

| Result | Location |
| --- | --- |
| Exact score formula, constructive attaining subsequence and arbitrary-competitor bound | [Alignment.lean](Alignment.lean), [Reversal.lean](Reversal.lean), theorem `separator_formula_min` |
| Distinct chamber signs give different score functions, and the integral change of variables | [Regions.lean](Regions.lean), theorems `different_supports` and `chart_identity` |
| Fence separation and exact optimum on distinct tagged rows of opposite types | [Fence.lean](Fence.lean), theorems `fence_split`, `tag_formula` and `tagged_formula` |
| Lattice estimates, real-parameter asymptotics and simultaneous assembly of all rows | [Paper](paper.pdf), mathematical proofs |
| Exact independent weighted-LCS checks on the seven-cell DNA example, all six pair projections of a four-row alignment in each cell, and 1,152 further cases | [verify.py](verify.py) |
