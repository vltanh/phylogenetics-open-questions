# When extra taxa help or hurt quartet estimation by neighbor joining

This draft partially answers [stjohn2003.1](../../../questions/stjohn2003.1.json). Under stationary JC69 with all edges rescaled together, extra taxa can help or hurt quartet estimation by global neighbor joining. An explicit five-taxon family gives expected limiting quartet accuracy of zero for global NJ and two fifths for local NJ with the declared clipping rule. Local NJ and exact local likelihood recover the focal quartet with probability tending to one. Global NJ has limiting inferior focal error at least one sixteenth for corrections that retain the ordinary JC formula whenever it is defined.

In a second pair of models, the same clipped global NJ estimator recovers the respective focal topologies, while the focal alignments become statistically indistinguishable. This result concerns explicit model families and the specified high-rate and sequence-length scaling. The historical benchmark over random topologies and branch lengths remains open.

- [Paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary sources and earlier work](docs/SOURCES.md)
- [Lean statements](lean/GlobalNJRates/Main.lean) and [standalone Palomar source](palomar-global-nj-rates.tar.gz)

Run `python -B checks/verify.py` to reproduce the exact NJ comparisons, remote-clade extension, pairwise covariance and Fourier path checks. Ten Lean proof obligations remain unfinished. The stochastic limits, likelihood comparison and information bound leave manuscript bridges. The archive includes pinned Lean and Mathlib revisions, Challenge and Solution sources, Comparator configuration and v0.4 metadata. Lean and Comparator compilation were deferred.

Katherine St. John, Tandy Warnow, Bernard Moret and Lisa Vawter posed the question. The-Anh Vu-Le directed this work. OpenAI Codex (GPT-6.2) assisted with the mathematical draft, finite checks and Lean statements.
