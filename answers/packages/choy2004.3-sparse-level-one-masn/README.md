# Sparse dynamic programming for maximum agreement of level-one networks

The algorithm finds an exact topological agreement score and returns an agreement tree. For two inputs on $n$ integer-indexed labels, it visits the $K$ pairs of full or trimmed states sharing a reachable label and uses $O(n+K)$ deterministic time and space. If the longest root-to-leaf paths have lengths $h_1$ and $h_2$, then $K\le16n(h_1+1)(h_2+1)$. Two logarithmic-height inputs therefore take $O(n\log^2 n)$ time and space. The worst case remains quadratic for this algorithm.

This is a partial answer to [choy2004.3](../../../questions/choy2004.3.json). It uses the topological objective with suppression after edge deletion, as made explicit in Jansson and Sung's §1.1 and Lemma 9. The paper gives a small case where a literal direct-subgraph objective differs. [Corrected author manuscript](https://www.df.lth.se/~jj/Publications/nested12_NTTCS2008_corrected.pdf)

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Lean statement map and unfinished proofs](LEAN.md)
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)
- [Reproduction script](checks/verify.py), run with python checks/verify.py

The script compares the sparse implementation and emitted tree with explicit switchings and all leaf subsets on 181 input pairs. Choy, Jansson, Sadakane and Sung posed the question and gave the original recurrence. The-Anh Vu-Le directed the research. OpenAI Codex developed the sparse algorithm, compared the source formulations, and prepared the manuscript, checks and uncompiled Lean draft.
