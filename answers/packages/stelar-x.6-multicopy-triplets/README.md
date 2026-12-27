# Copy-normalized triplet weights for STELAR-X

Draft resolution of [stelar-x.6](../../../questions/stelar-x.6.json). This extends the STELAR-X transition to multicopy gene trees by averaging over one independently selected copy per species. It distinguishes fully orthologous triplets from the remaining support with supplied node tags. An outgroup-anchored version gives a consistent rooted ingroup objective under a positive modal-quartet gap, including the stated DLCoal case.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](docs/RESEARCH.md)
- [Prototype](src/weights.py) and [exact checks](checks/verify.py)
- [Lean proofs](lean/README.md) and [source archives](SUBMISSION.md)

Run `python -B checks/verify.py` from this directory using the Python standard library. Reuse set or frozenset candidate sides to avoid indexing taxa absent from a locus. The candidate dynamic program supplies legal disjoint sides as frozensets. The arithmetic and modal-score statements are checked in Lean, while the tree arguments and sampling guarantees are in the manuscript.
