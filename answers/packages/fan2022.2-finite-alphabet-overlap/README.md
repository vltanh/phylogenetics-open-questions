# Fixed-length word counts under stationary substitution

Draft answer to [fan2022.2](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/fan2022.2.json). For independent columns on a fixed finite alphabet and fixed row set, the whole-alignment overlapping word counts are mutually contiguous under any two strictly positive site laws with the same row marginals. Their total variation stays below one by a positive margin. If a row marginal differs, the distance tends to one. This includes every pair of positive-length four-state Jukes–Cantor trees on the same labeled leaves.

- [Draft paper in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Original question and related work](docs/SOURCES.md)
- [Exact checks](checks/verify.py) for coordinate reconstruction, unit block replacements, adjacent tagged blocks and example quartet site laws
- [Lean definitions](lean/KmerOverlap/Core.lean), [declaration targets](lean/palomar/KmerOverlap/Challenge.lean) and [scope](LEAN.md)
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Run the exact checks with `python checks/verify.py` from this directory. They cover 14,845 word-count projections, 182 replacements, 182 adjacent replacement pairs, and 512 exact site masses for two synthetic JC quartets. A separate Codex agent read the proof and checked the coordinate reconstruction, anchored replacements, conditional multinomial bounds, contiguity and tree-model quantifiers.

Fan, Legried and Roch posed the question. The-Anh Vu-Le directed this research. OpenAI Codex developed the proof and drafted the paper, checks and Lean targets.
