# Exact incremental alignment with quasi-affine gap penalties

The draft addresses the quasi-affine implementation in [konagurthu2006.2](../../../questions/konagurthu2006.2.json).
The algorithm retains the state changes caused by projected all-gap
columns and joins forward and backward costs at the same coordinate
and incoming mask. The incremental shadows preserve all optimal
alignments on the full row set and its intermediate subsets. A
partial-assignment transform evaluates a dense coordinate on $k$
rows in $O(k3^k)$ arithmetic operations.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary sources and prior work](docs/SOURCES.md)
- [Lean results](lean/QuasiShadows/Results.lean) and [standalone archive instructions](SUBMISSION.md)

The finite checks use toy input words. They enumerate paths, compute
labelled distances by independent exact graph relaxation and
check tied optimal projections.

```sh
python -B checks/verify.py
python -B checks/verify_independent.py
```

Lean verifies reset erasure, cost additivity and finite conditioned
minima, and the exact transform. The manuscript proves the
projection slack, global pruning and operation bounds.
