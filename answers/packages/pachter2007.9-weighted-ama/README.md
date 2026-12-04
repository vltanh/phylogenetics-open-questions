# Class-weighted alignment metric accuracy

This package answers `pachter2007.9`. Fixed classes assign weights to match
and gap features. The draft precisely characterizes when those weights
give a metric. The minimum nonzero separation, or a zero-distance witness,
comes from a shortest increasing alternating path. Given posterior match
marginals, an exact pairwise decoder minimizes expected weighted distance.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and statement audit](docs/statement-map.md)
- [Exact checker](checks/verify.py)
- [Lean draft](lean/WeightedAMA/Main.lean) and [Palomar metadata](lean/palomar/WeightedAMA/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run `python3 checks/verify.py`. The reference verifier uses exact rational
arithmetic. The minimum-separation test allows zero feature weights and
can recover a pair of distinct alignments that they collapse. Empirical
weight calibration and exact joint multiple alignment remain separate
questions. Twelve Lean proofs are unfinished. Lean and Comparator
compilation were deferred.

Ariel S. Schwartz posed the question. The-Anh Vu-Le directed the work.
OpenAI Codex assisted the mathematical development, exact checks,
manuscript and Lean draft.
