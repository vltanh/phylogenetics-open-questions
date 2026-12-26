# The source pair can change the final beam-through alignment

In the exact matching case of the original cut-preserving beam-through procedure, starting with pair (1, 2) forces the full-height beam KQ. Starting with (1, 3) forces LW. This holds for single-pair harvesting and for the prescribed disjoint pairs. Two rows disagree on the order of KQ and LW, so a final alignment can preserve at most one of these cuts. [Catalogue question cao2005.1](../../../questions/cao2005.1.json)

The unpadded pairwise optima are unique at the scores in Example 1. The witness persists under row-private flanking padding and a strict range of linear scores. [Cao, Shen and Gong, Sections 2, 3 and 5](https://doi.org/10.1109/ICMLC.2005.1527954)

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact replay](checks/verify.py) and [independent oracle](checks/oracle.py)
- [Lean scope](docs/FORMAL_SCOPE.md) and [standalone archive](submission/palomar-source.tar.gz)

Both replays use the Python standard library.

    python checks/verify.py
    python checks/oracle.py
    python checks/package.py --check
