# Factored sampling and maximum likelihood on a TKF91 star

This draft addresses [`miklos2002.1`](../../../questions/miklos2002.1.json), Miklós's question about fast sampling to the maximum-likelihood alignment. Its fixed-parameter star sampler retains the visible ancestral family marks and marginalizes invisible families and ancestral letters. A product over independent leaf coordinates replaces the dense survivor/newborn subset update. It supports exact finite-temperature draws and a uniform draw among all marked maxima. With hidden newborn-block boundaries, a binomial expansion supports exact integer-temperature draws, including an explicit near-maximum guarantee.

A positive-time example gives an exponentially rare unique maximum under bounded-temperature exact sampling even though the maximum is easy to compute directly. The full prefix grid still limits the algorithm to small stars. The draft leaves general large-tree optimization and the exact maximum of arbitrary alignment projections open.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact rational checks](checks/shuffling.py), run with `python3 checks/shuffling.py`
- [Draft Lean and Palomar status](LEAN.md)
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

István Miklós posed the question and developed the star recursion. The-Anh Vu-Le directed this work with OpenAI Codex assistance.
