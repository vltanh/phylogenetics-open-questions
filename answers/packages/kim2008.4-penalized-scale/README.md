# Scalable fitting of the site-variance phylogenetic likelihood

This draft advances kim2008.4 for the original Kim–Sanderson Jukes–Cantor matrix-variance objective. A two-pass expectation calculation gives the sufficient information for every site and edge. A mean-augmented generalized EM step uses one independent concave scalar update per parameter. The exact M-step uses one scalar center search per edge. The same objective gives certified conditional profiles for the central edges of nearest-neighbor interchanges.

A synthetic instance with 100 taxa and 10,000 distinct patterns uses 1.97 million site-edge parameters. The recorded run evaluates six increasing steps in 3.058 seconds and all 194 NNI alternatives in 1.208 seconds. These measurements cover the stated fixed-topology updates and conditional topology profiles. Global optimization and more general substitution models remain open.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit and benchmark conditions](docs/RESEARCH.md)
- [Reference implementation](src/site_fidelity.py) and [checks](checks/verify.py)
- [Lean and Palomar draft](SUBMISSION.md), [archive](submission.zip), [checksum](submission.zip.sha256)

Run `python -B checks/verify.py` with the pinned dependencies in `requirements.txt`. Add `--benchmark` for the seeded scale run.

Junhyong Kim and Michael J. Sanderson formulated the objective. The-Anh Vu-Le directed this study. Lean proves the cutoff product inequality, the conditional box gap given a supporting inequality and the finite residual estimate given per-step ascent. The remaining targets contain proof placeholders.
