# Small-block alignment seeds for metric sum-of-pairs annealing

This package addresses [huo2007.2](../../../questions/huo2007.2.json), the alternative-seed question in Section 5 of Huo and Stojkovic's SASAlign paper. The [manuscript](docs/paper.pdf) gives a seed from weighted alignments of small row groups with tree incidence, an exact search over width-limited partitions of a fixed guide order, and a global optimum when the positive-savings interaction graph has bounded biconnected blocks. In the synthetic seven-row family, both block seeds beat every alignment with optimal projections on the spokes of a single center. A fixed-word annealer that retains its incumbent guarantees the best supplied seed cost for every finite run.

The proofs use the additive metric sum-of-pairs model of the source's Section 3.1. The source also reports BLOSUM-based iterations and BAliBASE reference-pair SPS. Performance under those scores and integration into the original SASAlign program remain untested.

- [TeX manuscript](docs/paper.tex), [sources and earlier work](docs/SOURCES.md), and [credits](docs/CREDITS.md)
- [Exact solver](checks/solver.py) and [synthetic checks](checks/verify.py)
- [Lean model](lean/BlockSeeds/Model.lean), [proof targets](lean/palomar/BlockSeeds/Solution.lean), and [statement map](lean/palomar/BlockSeeds/formalization.yaml)
- [Standalone Palomar source archive](submission/huo2007.2-block-seeds-palomar.zip) and [checksums](submission/SHA256SUMS)

Run the reproducible checks with Python 3 and its standard library.

```sh
python checks/verify.py
python checks/package.py --check
```

In the solver an input word is a tuple of hashable alphabet symbols and `None` is reserved for gaps. Alignments are tuples of rows and rows are tuples of aligned entries. `bag_seed` returns an alignment and an upper bound for a supplied incidence tree. `path_seed` also returns the chosen bags for a supplied guide order and maximum bag size. `exact_interaction_seed` returns a global minimum or `None` when some interaction block exceeds the cap. The annealer's output is the best retained alignment and its metric cost. [Submission and verification scope](SUBMISSION.md)
