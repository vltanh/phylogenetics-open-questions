# Exact normalized NNI scoring for maximum-likelihood supertrees

Answer to `steel2008.5`. Steel and Rodrigo ask for a search algorithm for maximum-likelihood supertrees. This package implements an NNI hill climb for their exponential Robinson–Foulds model on binary trees with fixed input error parameters. Each candidate move uses the topology-dependent normalizers. [Steel and Rodrigo, 2008, p. 248](https://doi.org/10.1080/10635150802033014)

The algorithm represents open-component polynomials by values at integer nodes. A single pair of tree sweeps and a cut-edge identity give all NNI neighbor normalizers in quadratic arithmetic time per input restriction. The search has a certified local stopping condition and permits arbitrary overlap among input taxon sets. Rooted RF reduces to the same calculation by adding a common outgroup. The operation count is for exact arithmetic and does not bound the bit sizes of the rationals.

A six-leaf construction shows a strict ranking reversal when the normalizers are omitted, even with equal input error parameters. The manuscript distinguishes L.U.St.'s published approximate SPR approach from the exact objective and credits the cut expansion and normalization correction to Bryant and Steel. [Bryant and Steel, 2009](https://doi.org/10.1109/TCBB.2009.32), [Akanni et al., 2014](https://doi.org/10.1186/1471-2105-15-183)

## Reproduce

```sh
python -B checks/verify.py
```

The reference code uses exact rational arithmetic for the parameter `q = exp(-2 beta)` and takes adjacency maps of binary trees. Leaves have nonnegative integer identifiers and internal vertices have negative identifiers. `nni_gains` takes the candidate tree and pairs of input trees and rational parameters. `climb` returns an NNI-local maximizer.

- [TeX manuscript](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact search and normalizer evaluator](code/rf_search.py)
- [Pinned Lean draft](lean/) and [Palomar metadata](lean/palomar/RFSearch/)
- [Standalone source archive](submission.zip) and [checksum](SHA256SUMS)

The eight Lean statements cover the cut algebra, interpolation, move ratio, strict ascent, and reversal inequality. The Solution has seven unfinished proofs. The graph-to-branch encoding, exact whole-tree operation count, rooted reduction and restriction bookkeeping are proved in the manuscript and checked in the reference implementation where applicable. Lean compilation and Comparator execution are deferred.

Research directed by The-Anh Vu-Le, with mathematical analysis, drafting, code and draft formalization by OpenAI Codex.
