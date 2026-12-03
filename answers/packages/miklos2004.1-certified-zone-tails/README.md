# Certified finite-state truncation of the Long Indel alignment recurrence

This partial answer to [miklos2004.1](../../../questions/miklos2004.1.json) uses the four fixed-time chop-zone tables of Miklós, Lunter and Holmes. At cap $c$, a single-character weighted pair machine preserves every coupled table entry on $\{0,\ldots,c\}^2$, including the no-homology branch. A second machine bounds the omitted contributions using supplied product tail bounds. The two machines take $O((c+1)^2(m+1)(n+1))$ arithmetic operations on strings of lengths $m,n$. The truncated posterior equals the target posterior conditioned on all zones obeying the cap. The bracket on likelihoods certifies its total variation error.

A flat enclosure is always available for probability tables. The useful cap depends on the pair and on the envelope. Computing reliable input tables from the exact continuous-time process and obtaining a cap uniformly effective over observed pairs remain open in this package.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior-work comparison](RESEARCH.md)
- [Exact rational checker](checks/verify.py) for 625 likelihood comparisons and 442 posterior checks, including asymmetric tails, empty inputs, and a no-homology path
- [Lean statement draft](lean/README.md) and [standalone Palomar archive](palomar-source.zip) with [SHA-256](palomar-source.zip.sha256)

Run the checker with Python 3.10 or later from this directory using:

    python checks/verify.py

The question and chop-zone factorization are by István Miklós, Gerton A. Lunter and Ian Holmes. The-Anh Vu-Le directed the work. OpenAI Codex developed the draft argument, checker, Lean statements and Palomar files. Lean compilation was deferred and nine proof bodies remain unfinished.

The [first-order obstruction](first-order-obstruction/README.md) complements the capped algorithm. It gives a fixed-state short-time error bound for a nongeometric elementary rate law.
