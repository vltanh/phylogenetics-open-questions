# Sequence-length bounds for two full-distance methods

The draft concerns [`erdos1999-part1.2`](../../../questions/erdos1999-part1.2.json), the question in Part I, §6.3, p. 181. Part II, §6.3, Eq. (37) and Theorem 13 give sufficient CFN sequence lengths. This package adds a necessary bound for both algorithms when they use the literal pairwise logarithmic correction and stop if any required distance is undefined. [Part I, author copy](https://users.renyi.hu/~elp/Short/ErdosSSW-RSA99.pdf) · [Part II](https://doi.org/10.1016/S0304-3975(99)00028-6).

For fixed positive edge-rate bounds below one half, the log sample length is of order √n for fixed high confidence on uniform binary leaf-labelled trees. Joint success over topology and sites tends to one exactly when log(k)/√n tends to infinity. On root-suppressed Yule–Harding trees, a sufficiently large power of n suffices and a sufficiently small power gives success at most one half asymptotically. The exact Yule–Harding exponent and the behavior of methods that complete or discard saturated entries remain open here.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Lean draft and scope](LEAN.md)
- [Standalone Palomar source package](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

The-Anh Vu-Le directed the research and maintains the package. OpenAI Codex developed the argument and drafted the paper and Lean source. Credit for the earlier upper bounds and random-tree results belongs to their cited authors.
