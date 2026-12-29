# Hard instances and an exact tractable class for long-distance genome parsimony

This draft partially answers `warnow2005.8` for signed circular genomes with
the same unique markers. Exact breakpoint phylogeny is NP-hard when all
observed pairs are near the maximum distance. Both problems are NP-hard when every optimum has long distances on every pendant edge and any
fixed fraction below one of the internal edges. In the breakpoint case both promises can hold
simultaneously. For guarded orientation
characters, an exact algorithm reconstructs ancestral orders and an optimal
topology when the largest incompatibility component of the observed splits
is small. The algorithm also handles the breakpoint padding described in the
paper.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior work](RESEARCH.md)
- [Independent finite checks](checks/verify.py), run with Python 3
- [Draft Lean statements](lean/LongEdgeParsimony/Main.lean)
- [Standalone Palomar source archive](submission.zip), including pinned Lake
  dependencies, Challenge and Solution modules, comparator metadata and the
  paper

The Lean draft has six unfinished proofs. It states the guarded score
identities, the boundary count, the endpoint lower bound, the modular padding
score and distance promise, the per-displayed-edge distance lower bounds and
the block score formula. The manuscript contains the polynomial reductions,
the graft construction and asymptotic time bounds. Lean and Comparator
compilation were deferred.

Tandy Warnow posed the question. OpenAI Codex derived and drafted the results
under The-Anh Vu-Le's direction.
