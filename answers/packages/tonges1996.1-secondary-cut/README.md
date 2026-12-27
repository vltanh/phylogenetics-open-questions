# The complexity of choosing a divide-and-conquer alignment cut

**tonges1996.1 · Literature for the arbitrary-row DCA generalization · Claimed hardness and tractable restriction.** Stoye, Perrey and Dress developed a search for a tuple of cuts with one fixed midpoint. The DCA software and Stoye's later treatment implemented the generalization that Tönges and colleagues had announced. [Original paper](https://doi.org/10.1016/0378-1119(96)00123-0) · [1997 search algorithm](https://doi.org/10.1016/S0893-9659(97)00013-X) · [DCA implementation](https://doi.org/10.1093/bioinformatics/13.6.625) · [1998 account](https://doi.org/10.1016/S0378-1119(98)00097-3)

Even a single cut minimizing the secondary objective is APX-hard. The reduction uses a unique longest word of length four, its prescribed midpoint, and remaining words of length three. With a fixed nine-letter alphabet and one fixed metric it needs only pair weights zero or one. With every pair of weight one, it uses an input alphabet and an input metric. In both versions, every off-diagonal distance is one or two. The reduction from cubic MAX CUT has L-reduction constants (1,1). For unit or product weights, fixed alphabet and fixed maximum length together give polynomial time by aggregating identical nonanchor words. These conclusions concern the cut heuristic's own objective. [Draft paper](docs/paper.pdf) · [TeX source](docs/paper.tex)

Run `python -B checks/verify.py`. The implementation constructs the actual words and metric, computes true pairwise secondary matrices and supplies an exact product-weight algorithm. The checks cover all 87,112 cut assignments in 202 sparse- and unit-weight graph instances and 40 further aggregation instances. [Algorithms](checks/secondary.py) · [Verification](checks/verify.py)

## Lean formalization

The proofs cover the [edit costs and tables](lean/SecondaryCut/Edits.lean), [graph reduction and cut repair](lean/SecondaryCut/Reduction.lean), and [identical-word aggregation](lean/SecondaryCut/Aggregation.lean). The manuscript gives the complexity-class transfer and running-time analysis.

Run `lake build` from `lean/` with the pinned toolchain. Lean, NanoDa, and verified Con-Ron accepted all 17 targets. The [source archive](submission.zip) contains the manuscript, proofs, and executable examples. [Formalization metadata](lean/palomar/SecondaryCut/formalization.yaml)
