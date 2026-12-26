# Choosing the site-variance penalty

Draft for [kim2008.1](../../../questions/kim2008.1.json). The training objective is Kim and Sanderson's site-specific Jukes–Cantor likelihood with a branchwise site-variance penalty. The paper profiles it by a single branch mean and bounds the approximation error of joint-grid fitting. For a finite list of training fits, it gives a complete-pattern predictor, reports penalties that remain statistically unresolved, and bounds the predictive regret of the largest retained penalty on independent validation sites.

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and literature audit](docs/RESEARCH.md)
- [Quartet Python prototype](src/quartet_pl.py) and [synthetic checks](checks/verify.py)
- [Lean statement map and Palomar notes](SUBMISSION.md)
- [Standalone source archive](submission.zip), [checksum](submission.zip.sha256), and [manifest](MANIFEST.json)

Run `python -B checks/verify.py` with Python 3.10 or later. All checks use synthetic inputs and the standard library. The quartet prototype exhausts a small floating-point grid. The mathematical certificate can also use rigorously enclosed grid scores. Lean and Comparator were deferred.

Junhyong Kim and Michael J. Sanderson formulated the penalty and posed the selection question. The-Anh Vu-Le directed this work. OpenAI Codex assisted with the research, proofs, software, checking and Lean draft.
