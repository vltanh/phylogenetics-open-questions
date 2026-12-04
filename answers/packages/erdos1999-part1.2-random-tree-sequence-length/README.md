# Sequence-length bounds for two full-distance methods

This draft advances [erdos1999-part1.2](../../../questions/erdos1999-part1.2.json), the question in Part I, §6.3, p. 181. Part II gives sufficient lengths from the model diameter. This package compares ordinary neighbor joining and the Agarwala single-pivot fit under the literal pairwise logarithmic correction, with failure if any entry is undefined. [Part I](https://users.renyi.hu/~elp/Short/ErdosSSW-RSA99.pdf) · [Part II](https://doi.org/10.1016/S0304-3975(99)00028-6)

Below the weighted-diameter threshold, the probability of obtaining a complete finite matrix tends to zero. For uniform leaf-labelled topologies with independent bounded positive branch lengths, the Brownian-tree diameter determines the limiting recovery probability. For root-suppressed Yule–Harding topologies with independent bounded positive branch lengths, the published branching-random-walk speed determines the exact leading polynomial exponent. The paper also gives minimax thresholds over prescribed positive branch-length bounds. Behavior at the exact Yule–Harding threshold and after replacing saturated entries remains open.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](checks/source-audit.md) and [witness checker](checks/verify.py)
- [Lean draft and scope](LEAN.md)
- [Standalone Palomar source package](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

The-Anh Vu-Le directed the research. OpenAI Codex developed the arguments and drafted the manuscript, checker and Lean source. The cited authors supplied the prior algorithms and random-tree limit theorems.
