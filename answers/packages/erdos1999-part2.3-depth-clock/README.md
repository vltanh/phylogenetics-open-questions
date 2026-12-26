# Weighted quartet depth on nearly clocklike trees

This is a partial answer to `erdos1999-part2.3`. Erdős, Steel,
Székely, and Warnow ask in §8, pp. 114–115 whether biologically
realistic trees have much smaller weighted quartet depth than
weighted diameter. The draft proves a sharp bound from the spread
of root-to-leaf distances and gives linear-time diagnostics for
both weighted depth and optimal clock fitting.

- [Paper source](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact checks](checks/verify.py), runnable with Python 3
- [Pinned Lean draft](lean/README.md) and [standalone Palomar source](clock-depth-palomar.zip)

The prevalence of a large geometric separation in biological
datasets and the actual sequence-length requirements of the
compared methods remain open. Six draft Lean proofs remain
unfinished. Lean and Comparator compilation were deferred.
OpenAI Codex developed the draft under vltanh’s direction.
