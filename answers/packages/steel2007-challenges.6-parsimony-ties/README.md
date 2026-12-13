# Tie breaking changes the admissibility of maximum parsimony

For each stationary symmetric Poisson alphabet with at least two states, maximum parsimony with a fixed priority order among tied topologies is admissible. With at least five taxa and sixteen sites, every rule giving positive probability to each tied minimizer is inadmissible. A competing rule weakly improves correctness at every tree and every positive finite branch vector, and strictly improves it on an open dense set of branch vectors on each topology.

This is a **Partial** answer to Steel’s question `steel2007-challenges.6`. The source leaves tie handling unspecified. The manuscript covers two conventions, including uniform random selection. The smallest fixed sample sizes for a full-support random tie rule and general data-dependent tie rules remain to be classified. Steel's separate question about maximum likelihood is recorded as `steel2007-challenges.7`.

- [Paper](docs/paper.pdf), [TeX](docs/paper.tex), and [source and formalization audit](docs/SOURCE-BRIDGE.md)
- [Standalone Lake and Palomar source](lean/) and [compressed source package](palomar-source.tar.gz)
- [Exact checks](checks/verify.py). Run `python3 checks/verify.py` from this directory.

The exact script tested 720 comparisons on five leaves and evaluated rational restricted matrices for alphabets of size 2, 3, 4 and 5. In each case the donor determinant was zero, the recipient determinant was nonzero, and the direct expectation over both four-site blocks equalled its square. The manuscript was compiled twice with pdfLaTeX. Two library proof bodies and two deliberate Challenge placeholders remain. Lean compilation, axiom audit, Comparator and Palomar preflight were deferred.

Mike Steel posed the question. The Formal Phylogenetics catalogue identified it for investigation. OpenAI Codex developed the arguments, computational checks, manuscript and source draft at the project maintainer’s request. No human mathematical review is recorded.
