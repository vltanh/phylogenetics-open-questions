# Rejection-free profile realignment under PIP

This draft answers [pip.1](../../../questions/pip.1.json) with an exact conditional update of a multiple alignment block and its insertion rate. At fixed insertion rate, a width-dependent sum-product recursion gives rejection-free traceback. With an exponential rate prior, integrating that rate absorbs the global alignment-width factor, so the same two-dimensional table as the source's fast proposal gives an exact draw. Integer-shape Gamma priors require only a bounded number of coefficients per cell. The draft describes how to combine the update with local topology resampling.

Read the [manuscript](docs/paper.pdf), [TeX](docs/paper.tex), and [source and research notes](docs/RESEARCH.md). Run `python -B checks/verify.py` from this directory for the exact synthetic checks in Python 3.10+.

The [standalone Palomar package](submission.zip) includes the manuscript, reference code, checks, and pinned Lean project. The Lean draft has three unfinished proofs. [Submission documentation](SUBMISSION.md).

Bouchard-Côté and Jordan introduced the PIP likelihood and posed the question. Redelings and Suchard developed the related joint-resampling approach, and Maiolo et al. developed PIP profile optimization and stochastic traceback. Codex drafted the collapsed kernel, proof, Lean statements, and checks under vltanh's direction.
