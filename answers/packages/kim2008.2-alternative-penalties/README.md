# Alternative site-heterogeneity penalties

Draft answer to [kim2008.2](../../../questions/kim2008.2.json). It gives a centered transition-row entropy penalty, a closed-form penalty for shared Olsen branch profiles, and a marginal rate-weight penalty for approaching an integrated Gamma model. A two-leaf counterexample distinguishes fixed empirical rate assignments from integration against the same histogram.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and literature audit](docs/RESEARCH.md)
- [Python implementation](src/penalties.py) and [synthetic checks](checks/verify.py)
- [Lean statement map](docs/FORMALIZATION.md) and [local replay](SUBMISSION.md)
- [Standalone archive](submission.zip), [checksum](submission.zip.sha256), and [manifest](MANIFEST.json)

Run `python -B checks/verify.py` and `python -B checks/independent.py` with Python 3.10 or later. The checks use synthetic inputs and the standard library. The fixed-tree optimizer returns a numerical estimate of the objective gap.
