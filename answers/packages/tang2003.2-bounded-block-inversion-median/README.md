# Certified bounded-block inversion medians

The draft supplies a linear-time median routine at fixed block width for signed linear permutations on the same markers. Zero gap certifies an exact median over the full reversal graph. The explicit width-three family has pairwise distances equal to half the marker count.

- [Draft article](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Source and scope audit](RESEARCH.md).
- [Finite comparison and reference algorithm](checks/verify.py). Run `python3 checks/verify.py` from this directory.
- [Lean statements](lean/BlockInversionMedian/Results.lean) and [standalone Palomar sources](submission/). Compilation is deferred. Five proofs remain unfinished.
