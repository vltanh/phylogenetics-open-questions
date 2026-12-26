# Root-sequence length bounds for tree reconstruction with long indels

This partial answer to [warnow2013.11](../../../questions/warnow2013.11.json) gives topology guarantees for a determinant method under state-independent insertions and deletions of overlapping blocks. With a supplied true alignment, a finite per-label deletion hazard suffices for consistency. Bounds on deletion lengths or a finite exponential moment give exponential error bounds.

For unaligned words the estimator chooses an increasing matching for each pair by maximizing its empirical joint determinant. The matching size is computed from the observed lengths. The guarantee allows positive insertion and deletion rates under explicit small-exposure and search-cost conditions. Finite first moments suffice for both block laws in this regime, even with infinite variances. General exposures and recovery of a common multiple alignment remain open.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source comparison](docs/SOURCES.md) and [proof correspondence](docs/FORMALIZATION.md)
- [Executable checks](checks/verify.py)
- [Lean library](lean/LongIndelLength/Main.lean), [Challenge](lean/palomar/LongIndelLength/Challenge.lean), [Solution](lean/palomar/LongIndelLength/Solution.lean), [Comparator](lean/palomar/LongIndelLength/comparator.json) and [standalone archive](palomar-long-indel-length.tar.gz)

Run the package checks and proof audit from this directory.

```sh
python3 -B checks/package.py
python3 -B checks/verify.py
(cd lean && lake build && lake env lean -DwarningAsError=true scripts/Audit.lean)
python3 -B checks/comparator.py
```

The Challenge contains the benchmark placeholders. The Solution and proof library pass the axiom audit. Local Comparator replay used Lean, NanoDa and verified Con-Ron.

Tandy Warnow posed the question. The-Anh Vu-Le directed this contribution.
