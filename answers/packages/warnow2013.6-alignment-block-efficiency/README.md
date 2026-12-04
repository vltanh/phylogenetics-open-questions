# Aligned sites and matched composition blocks in a Jukes–Cantor quartet

Partial answer to [`warnow2013.6`](../../../questions/warnow2013.6.json). Warnow asks whether a larger genome analyzed without a site alignment can outperform a more accurately analyzed smaller alignment. [Chapter §6.4.1, p. 123](https://doi.org/10.1007/978-1-4471-5298-9_6)

For two stationary JC69 quartet alternatives near a star, the optimal accuracy crosses at 171 long composition blocks per 208 correctly aligned sites, under the stated block-length condition. A direct count score achieves that limit when block lengths grow at any rate. A single global nucleotide composition profile has a positive limiting error, so one fixed finite alignment can beat arbitrarily long global profiles. The result assumes shared block labels and known substitution parameters. It leaves empirical performance with other summaries, unlabelled blocks, and mixed histories open.

- [Draft paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Original formulation and prior work](docs/SOURCES.md)
- [Draft Lean statements](lean/BlockInformation/Main.lean)
- [Pinned standalone Palomar package](palomar-alignment-block-information.tar.gz) and [metadata](lean/palomar/BlockInformation/formalization.yaml)
- [Exact small-instance checks](checks/verify.py), run with `python3 checks/verify.py`

The Lean draft has ten unfinished proofs. It represents the exact site law, block scores, comparison constants, and analytic transfer statements. The uniform local limit theorem, likelihood-ratio limits, and Gaussian covariance representation are manuscript bridges. Lean and Comparator compilation were deferred.

The-Anh Vu-Le directed the work. OpenAI Codex (GPT-6.2) assisted with the manuscript, exact checks, and Lean statements.
