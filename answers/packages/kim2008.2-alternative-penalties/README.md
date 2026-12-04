# Alternative site-heterogeneity penalties

Draft answer to [kim2008.2](../../../questions/kim2008.2.json). It gives a centered transition-row entropy penalty, a closed-form penalty for shared Olsen branch profiles, and a way to approach a gamma rate model by penalizing the marginal mixture weights. It also gives a two-leaf counterexample showing the difference between a fixed empirical histogram of fitted site rates and likelihood integration against that histogram.

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and literature audit](docs/RESEARCH.md)
- [Python prototype](src/penalties.py) and [synthetic checks](checks/verify.py)
- [Lean statement map and Palomar notes](SUBMISSION.md)
- [Standalone source archive](submission.zip), [checksum](submission.zip.sha256), and [manifest](MANIFEST.json)

Run `python -B checks/verify.py` with Python 3.10 or later. The checks use synthetic inputs and the standard library. The fixed-tree mixture optimizer returns an objective-gap bound evaluated in floating point. Lean and Comparator were deferred.

Junhyong Kim and Michael J. Sanderson proposed the alternatives. The-Anh Vu-Le directed this work. OpenAI Codex assisted with the research, proofs, implementation, checking and Lean draft.
