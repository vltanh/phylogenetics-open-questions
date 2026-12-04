# Exact triplet substitution likelihood on a singlet tree alignment

The model evaluates the substitution term for a supplied tree and single-letter alignment, including the presence or absence of positions in the ancestral rows. An edge draws a proposed triplet jointly and passes on only the matching positions. Independent insertions and row-specific reading phases allow gaps inside triplets. A column scan integrates the hidden letters, including the unused coordinates of each proposal. It recovers ordinary codon pruning when the alignment preserves the triplets.

The calculation takes time linear in the number of columns at fixed taxon count. It takes supplied substitution and insertion-letter parameters and can score an unrooted tree by averaging orientations under a specified root prior. The indel prior, phase inference and empirical calibration are outside the construction.

- [Paper and proofs](docs/paper.pdf) · [TeX source](docs/paper.tex)
- [Source and literature audit](docs/RESEARCH.md)
- [Synthetic rational check](checks/verify.py) · [Palomar correspondence](SUBMISSION.md)
- [Standalone package](submission.zip) · [SHA-256](submission.zip.sha256)

Run `python -B checks/verify.py` from the package directory. It compares the scan against an exhaustive marginal over realized triplets and checks normalization, root dependence, support restriction and codon pruning on synthetic inputs.

Benjamin D. Redelings and Marc A. Suchard posed the question. J. J. García Mesa, Z. Zhu and R. A. Cartwright developed the related pairwise COATi method. The-Anh Vu-Le directed this research and Codex assisted with the proof, audit, manuscript, checks and draft Lean statements. Lean compilation and Comparator were deferred.
