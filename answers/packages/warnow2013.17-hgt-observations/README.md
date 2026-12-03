# Species-tree recovery from alignments and quartet laws under replacement transfer

This draft partially addresses [`warnow2013.17`](../../../questions/warnow2013.17.json). A split filter converts neighbor joining into a certified short-edge contraction. Uniform pairwise concentration gives an explicit polynomial number of sites per locus, and the Daskalakis–Roch reconstruction then applies at sufficiently small constant transfer rates. In a separate four-taxon model with unknown donor rates, the population unrooted quartet law ceases to identify the species split at total intensity `log(2)`.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Executable finite checks](checks/verify.py)
- [Lean statement inventory](docs/REPORT.md)
- [Source review and credits](docs/PRIOR_WORK.md)
- [Pinned standalone Palomar source archive](submission.zip)

Run `python3 checks/verify.py` for exact split-index, neighbor-joining and quartet history checks. Lean v4.37.0-rc1 and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Seven library proofs remain unfinished. Lean and Comparator compilation were deferred.
