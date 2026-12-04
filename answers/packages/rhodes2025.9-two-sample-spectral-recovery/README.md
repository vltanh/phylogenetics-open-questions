# Two-sample spectral recovery of ancestral phylogenetic networks

A partial answer to [Rhodes et al., Section 7.3](https://doi.org/10.1016/j.aam.2024.102804).

The exact coalescence-time law of two copies from one hybrid taxon identifies
its ancestral population graph, event ages, population rates and local
inheritance parameters when event ages and positive constant edge rates
are distinct and edge durations are positive.

With at most \(B\) ancestral edges including the root stem, a common known
Jukes–Cantor clock, and conditionally independent sites sharing one genealogy,
the exact law of a linked block of \(8B^2-1\) sites suffices. A single unknown
global clock instead identifies age and rate in mutation-time units. The
result leaves equal or time-varying rates, coincident events and stable
finite-sample reconstruction open.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Lean history and density proofs](lean/SpectralRecovery/History.lean)
- [Finite linked-block sample extension](lean/SpectralRecovery/SequenceLaplace.lean)
- [Palomar theorem alignment](lean/palomar/SpectralRecovery/formalization.yaml)

Run Lake in the Lean project with its pinned toolchain.

~~~sh
cd lean
lake build
~~~

All 29 targets cover the finite event histories, edge-record uniqueness,
inheritance inversion, finite linked-site moments, endpoint normalization and
the all-sample extension. The manuscript supplies the continuous probability
and graph interpretations, including compact-interval moment uniqueness.

The [exact spectral decoder](checks/spectral_decoder.py) requires SymPy.
Run it with no arguments to reproduce its two-component example. The input
consists of exact density values in a known event-free interval.

Research directed by The-Anh Vu-Le and developed with OpenAI ChatGPT agents.
