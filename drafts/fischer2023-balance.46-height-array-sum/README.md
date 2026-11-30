# Minimum-height rooted binary tree shapes

**Question:** `fischer2023-balance.46` ([catalogue](../../questions.tsv), [authors' problem statement](https://treebalance.wordpress.com/maximum-depth/)).
**Mathematical status: Claimed (complete under the explicit finite-sum interpretation of closed formula).** Formal status: source-reviewed draft, not compiled or kernel-verified.

For every height bound h, the number of n-leaf unlabeled unordered full binary shapes is given by a nonrecursive positive multinomial sum over O(h²) bounded integer indices. With h = ceil(log2 n) this counts every minimum-height shape. The paper also gives a bijection between all minimizing shapes and orbits of prefix-free pruning sets of the perfect height-h tree with deficit 2^h−n, and explicit counts for deficits 0, 1, 2, 3.

The minimum height and recurrence are known (Walter 2022; Fischer et al. 2023). The contribution is the array expansion and orbit characterization, not the recurrence. The authors' [companion page](https://treebalance.wordpress.com/maximum-depth/) reports the remaining characterization/closed formula problem; the full chapter was not accessible in this pass. A finite sum is a concrete nonrecursive formula; no elementary-product formula or runtime advantage is claimed. Novelty is provisional.

- [Draft manuscript](docs/paper.tex).
- [Lean core](lean/HeightCount/Core.lean); finite-list version of the same counting formula.
- [Palomar challenge](lean/palomar/HeightCount/Challenge.lean), [solution](lean/palomar/HeightCount/Solution.lean), [metadata](lean/palomar/HeightCount/formalization.yaml).
- [Independent exact checks](checks/verify.py).
- [Research and duplicate audit](RESEARCH.md).

Run `python3 checks/verify.py`; build the manuscript with `cd docs && latexmk -pdf paper.tex`. For Lean, `cd lean && lake exe cache get && lake build` then `lake env lake comparator --config=palomar/HeightCount/comparator.json` (not run here). The paper's orbit/shape correspondence, compressed array grouping and small-deficit corollary remain mathematical proofs rather than fully formalized statements. No submission to Palomar was made.
