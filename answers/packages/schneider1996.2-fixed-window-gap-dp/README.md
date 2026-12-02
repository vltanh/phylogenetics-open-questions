# Exact gap placement in fixed-width entropy alignments

[`schneider1996.2`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/schneider1996.2.json) asks how to add gapped rows to Malign's information-based alignment without enumerating every gap mask. The draft computes the best placement of a word of length \(\ell\) with \(g\) gaps in \(O((\ell+1)(g+1))\) operations after column tabulation. The same lattice gives all conditional gap probabilities. A simultaneous update for small groups of rows can improve singleton local optima. With an unbounded number of rows, deciding whether the conditional base entropy can reach zero at a fixed width is NP-complete for the binomial-mask objective, even over a binary alphabet. [Schneider and Mastronarde, §5](https://doi.org/10.1016/S0166-218X(96)00068-6)

The update holds the motif window and each input word fixed. It supports the suggested columnwise gap scores and the binomial mask penalty. GLAM2 supplied an earlier implementation of one-row stochastic traceback for a different, integrated-likelihood score. Bi and Rogan's Bipad optimized entropy for two blocks separated by one spacer. [GLAM2, Site Sampling](https://doi.org/10.1371/journal.pcbi.1000071) [Bipad, equations (2)–(4)](https://doi.org/10.1093/nar/gkh825)

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Executable checker](checks/verify.py) and [recorded results](checks/results.json). Run `python checks/verify.py` from this directory. The exact checks cover minima, gap probabilities, joint moves, and direct binary supersequence enumeration.
- [Lean definitions](lean/WindowGaps/Defs.lean) and [nine draft statements](lean/WindowGaps/Main.lean). Each proof is explicitly unfinished. The source package pins Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean and Comparator compilation were deferred.
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256).

The-Anh Vu-Le directed the research. OpenAI Codex derived the fixed-window optimization and hardness reduction, checked the examples, and prepared the manuscript and Lean draft. Schneider and Mastronarde, and Räihä and Ukkonen, are credited for their underlying formulations and results.
