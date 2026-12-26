# Minimum-height rooted binary tree shapes

**Question:** `fischer2023-balance.46` ([catalogue](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), [authors' problem statement](https://treebalance.wordpress.com/maximum-depth/)).
**Mathematical status: Claimed (complete under the explicit finite-sum interpretation of closed formula).** The pinned Lean build and local axiom audit passed.

For every height bound h, the number of n-leaf unlabeled unordered full binary shapes is given by a nonrecursive positive multinomial sum over O(h²) bounded integer indices. With h = ceil(log2 n) this counts every minimum-height shape. The paper also gives a bijection between all minimizing shapes and orbits of prefix-free pruning sets of the perfect height-h tree with deficit 2^h−n, and explicit counts for deficits 0, 1, 2, 3.

The minimum height and recurrence are known (Walter 2022; Fischer et al. 2023). The contribution is the array expansion and orbit characterization, not the recurrence. The authors' [companion page](https://treebalance.wordpress.com/maximum-depth/) reports the remaining characterization/closed formula problem; the full chapter was not accessible in this pass. A finite sum is a concrete nonrecursive formula; no elementary-product formula or runtime advantage is claimed. Novelty is provisional.

- [Draft manuscript](docs/paper.tex).
- [Lean core](lean/HeightCount/Core.lean); finite-list version of the same counting formula.
- [Palomar challenge](lean/palomar/HeightCount/Challenge.lean), [solution](lean/palomar/HeightCount/Solution.lean), [metadata](lean/palomar/HeightCount/formalization.yaml).
- [Independent exact checks](checks/verify.py).
- [Research and duplicate audit](RESEARCH.md).

Run the following commands from this directory.

```sh
python3 checks/verify.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
(cd docs && latexmk -pdf paper.tex)
```

The build passed for all three Solution targets and all 16 theorems in the core library. The independent check reproduced all 63 coefficients through height five. The manuscript proves the orbit and representative correspondences, array compression and small-deficit corollary. Comparator and NanoDa validation are pending.
