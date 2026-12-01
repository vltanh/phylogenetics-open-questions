# The best refinement of a center-star alignment

**carrillo1988.5 · Literature and Claimed.** Carrillo and Lipman asked for inexpensive feasible paths with good cost to restrict the subsequent exact search. They explicitly identified ambiguity after the pairwise center alignments had been fixed. Gusfield established the metric center-star guarantee. Bafna, Lawler and Pevzner later obtained stronger guarantees by aligning larger subsets. [Original, Sections 7–8](https://doi.org/10.1137/0148063) · [Gusfield](https://csiflabs.cs.ucdavis.edu/~gusfield/multmaster.pdf) · [Bafna, Lawler and Pevzner](https://doi.org/10.1016/S0304-3975(97)00023-6).

For additive sum-of-pairs costs, this package gives an exact insertion-slot characterization and a dynamic program on the distinct inserted words. Slots may be optimized independently, with every improvement tightening the corresponding Carrillo–Lipman upper bounds. Optimizing even a single nonempty slot is NP-complete for the ternary unit metric with a unique minimizing input center and unique optimal spokes. The duplicate-row lemma and source hardness result are credited in the paper. The global approximation applies to metrics, and the block optimization assumes additive column costs. [Paper](docs/paper.pdf) · [Source](docs/paper.tex).

## Computation and formalization

Run `python -B checks/verify.py` from this directory. The standard-library implementation in `checks/refine.py` accepts a center and one concrete pair alignment per other row. The checker independently optimizes over the full multidimensional position grid. Its cases cover 250 slot comparisons, 60 prescribed stars and 20 reductions.

The Lean project contains **13 draft, uncompiled targets**, six proof scripts and seven explicit proof obligations. The formal targets cover the actual alignment model, weighted recurrence, table sizes, incumbent bounds, unique-center gadget and threshold equivalence. The RAM accounting and conversion from Elias's source hardness theorem to the complexity classification are paper proofs. No Lean kernel or Comparator replay has been run. [Challenge](lean/palomar/StarRefinement/Challenge.lean) · [Solution](lean/palomar/StarRefinement/Solution.lean) · [Proof status](lean/StarRefinement/Results.lean) · [Palomar metadata](lean/palomar/StarRefinement/formalization.yaml).

Standalone package branch: `packages/carrillo1988.5`.
