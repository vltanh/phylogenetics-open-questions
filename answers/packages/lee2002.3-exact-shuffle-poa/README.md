# Exact shuffle calibration of local partial-order alignment

This draft addresses [`lee2002.3`](../../../questions/lee2002.3.json), posed by Christopher Lee, Catherine Grasso and Mark F. Sharlow in their 2002 paper, p. 463. It calculates the exact null tail of the maximum local affine score across every path in a fixed partial-order graph, including recombined paths. It gives certified bounds during counting and proves variable-alphabet counting hardness even for graphs made of single edges. The null is uniform over distinct queries of the same composition.

A signed adjustment has mean zero under that null. A threshold offset reports zero except when a valid conditional significance test retains the optimal score. Requiring zero for every permutation would suppress every discovery at the same composition. Learning a new graph-profile scoring matrix and measuring biological specificity remain outside the result.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Lean statement inventory](LEAN.md) and [standalone Palomar draft](palomar-source.zip) with [SHA-256 checksum](palomar-source.zip.sha256)
- [Exact Python implementation](checks/shuffle_poa.py) and [independent enumeration checks](checks/verify.py)

Run `python3 checks/verify.py` from this package. The checks enumerate small graph paths, local substrings and alignments independently of the POA score frontier, then check exact counts, intermediate bounds and the forbidden-adjacency reduction.

The-Anh Vu-Le directed the research. OpenAI Codex developed the argument, checks and Lean draft. The source authors are credited in the manuscript.
