# Conditional score calibration for LocARNA-style clustering

The draft bounds how LocARNA's retained arc probabilities and background score parameter can alter pairwise scores. It relates those changes to the original quantile-clipped WPGMA merges, including the merge ties clipping creates.

Under an explicit first-order Markov null on abstract words, conditioning on transition counts and the first symbol fixes both length and composition. Reusing each replicate word throughout its score matrix allows exact finite-sample calibration of selected WPGMA clusters. A separate connected-evidence rule controls mixed-class reports under cross-class pair nulls.

- [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source and literature audit](docs/RESEARCH.md)
- [Exact synthetic checks](checks/verify.py) · [Palomar correspondence](SUBMISSION.md)
- [Standalone source archive](submission.zip) · [SHA-256](submission.zip.sha256)

Run `python -B checks/verify.py` from this directory to reproduce exhaustive synthetic checks. The manuscript states the assumptions for pairwise and cluster control. Real-score benchmarks, genome-scale runtime, and Lean compilation remain unverified.

Sebastian Will, Kristin Reiche, Ivo L. Hofacker, Peter F. Stadler and Rolf Backofen posed the question. The-Anh Vu-Le directed the research and Codex assisted with proofs, literature review, writing, executable checks and Lean statements.
