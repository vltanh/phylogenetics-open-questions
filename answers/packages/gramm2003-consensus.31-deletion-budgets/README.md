# Deletion parameters for strictly order-preserving submatrices

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source and Lean audit](docs/REPORT.md)

Supplement to the manuscript for `gramm2003-consensus.31`. Theorem 2 gives a polynomial kernel for the sum of the row and column deletion budgets. It keeps original rows and columns and preserves each budget separately. The companion manuscript contains the anchored algorithm and the same two hardness constructions. This supplement also spells out their exact optimum values. [Question PR #711](https://github.com/vltanh/phylogenetics-open-questions/pull/711)

Trapp and Prokopyev's Propositions 1–2 already answer Gramm's request for tractable parameters using either total input dimension. Humrich, Gärtner and Garriga give an additional algorithm parameterized by the number of input columns. [Trapp and Prokopyev](https://doi.org/10.1287/ijoc.1090.0358) · [Humrich et al.](https://doi.org/10.1109/ICDM.2011.10)

The [Python solver](checks/opsm.py) accepts a nonempty rectangular matrix and two deletion budgets. It returns the retained rows and an admissible column order, or `None`. The kernel returns the original identifiers that must be kept in the reduced instance. The two graph constructors reproduce the hardness instances. Run `python3 -B checks/check.py` to repeat the finite checks.

The standalone source includes this manuscript, checks and the pinned Lake project under `lean/`. Five Lean target proofs are unfinished. Compilation and Comparator were deferred.
