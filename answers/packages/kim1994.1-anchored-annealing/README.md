# Fixed blocks for natural-gap annealing

For `kim1994.1`, a fixed block separates natural affine sum-of-pairs alignment costs on its two flanks exactly when each pair with a positive gap-opening cost contributes at least one residue somewhere in the block. If every pair has a positive opening cost, at most one row may be all gaps throughout the block.

With such blocks, MSASA swaps confined to intervals have the same score differences as they have in the full anchored alignment. One parallel round at fixed widths reproduces the same round in any serial order with the same draws. When the full alignment has a shared width cap, a budget recurrence allocates columns across intervals. The result gives the exact score and updates for supplied anchors. It leaves reliable anchor selection and speed at matched solution quality to empirical evaluation.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary sources and scope](docs/sources.md)
- [Checker](checks/verify.py)
- [Lean draft](lean/AnchoredAnnealing/Core.lean) and [standalone Palomar source](palomar-source.zip)
- [Credits](docs/CREDITS.md)

Run `python checks/verify.py` for 501,504 score comparisons under the anchor condition, 29 mixed-difference counterexamples when it fails, and budget checks across 13 caps using 2,015 complete anchored alignments. Five Lean proofs remain unfinished. Lean compilation and Comparator were deferred.
