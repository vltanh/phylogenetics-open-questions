# Binary softwired parsimony and the sharp hardwired gap

Fischer, van Iersel, Kelk and Scornavacca prove that computing the exact softwired score of one binary character is NP-hard even on rooted binary tree-child time-consistent networks. This resolves catalogue question `kannan2014.3` unless P = NP. Kannan and Wheeler's equality result applies to the adjusted hardwired score when the reticulation cycles are edge-disjoint. [Original question, §6](https://www.amnh.org/content/download/92476/1844691/file/KannanandWheeler2014.pdf#page=14) · [Published Theorem 4.3](https://doi.org/10.1137/140959948)

The [companion manuscript](docs/paper.md) proves the sharp gap $0\le H-S\le r$ between ordinary hardwired and softwired scores at $r$ reticulations. Its temporal tree-child ladder attains $H=r+1$ and $S=1$ for every $r\ge0$. A six-leaf example gives $H=2$, $S=1$ and adjusted score $2$ for every hardwired optimum.

All eight Lean targets passed the pinned build, axiom audit, and default-kernel Comparator. They cover the binary score inequalities and the exact ladder and six-leaf score formulas. The manuscript gives the concrete graphs and switching arguments and cites the hardness theorem. The shipped Comparator configuration also enables NanoDa.

```sh
python3 checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/BinaryGap/comparator.json
```

[Source audit](research/AUDIT.md) · [Verification record](research/VERIFICATION.md)
