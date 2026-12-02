# Likelihood-improving three-neighbor passes under TKF91

This package addresses [`miklos2002.4`](../../../questions/miklos2002.4.json). The fixed-tree algorithm keeps a concrete word at every internal vertex and an ordered pair trace on every edge. Each update finds the optimal center word and three incident alignments jointly in the complete-data likelihood. Strictly improving sweeps terminate at a three-neighbor local optimum.

The pair trace reversal preserves its score with the two endpoints transposed. The star dynamic program uses the published fifteen-state TKF91 kernel with maximum-product decoding, and includes center-only letters without a fixed ancestor length cutoff. Global optimization and marginal likelihood objectives after removing internal states are beyond the result.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact rational checks and reference algorithm](checks/verify.py), run with `python3 checks/verify.py`
- [Lean draft scope](LEAN.md)
- [Standalone Palomar source archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

István Miklós posed the question. Sankoff, Cedergren and Lapalme introduced the overlapping-star passes, and Jensen and Hein developed the probability kernel. The-Anh Vu-Le directed this work with OpenAI Codex assistance.
