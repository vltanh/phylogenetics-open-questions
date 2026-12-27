# Mathematical scope and audit

## Interpretation of the catalogue question

[Solís-Lemus and Ané](https://doi.org/10.1371/journal.pgen.1005896) pose a method question in the discussion on page 16. The objective here is the quartet pseudolikelihood of their equation (1) up to factors independent of the candidate. [Ané et al.](https://doi.org/10.1007/s00285-024-02050-7) give an arbitrary-level evaluator for a specified quartet in Algorithm 1. The shared state space concerns simultaneous evaluation on the unchanged DAG.

For any finite tip set and reticulation bound the manuscript specifies a finite search over simple rooted binary networks. It uses common parameter choices across rows. The classification is by equality of attainable CF images on the specified domains. Inclusions correspond to domination of optimized scores even under tests with common gene-tree outcomes if the smaller candidate's tables admit joint laws for those readouts. At a shared table, every compatible topology label remains a possible explanation. Eventual selection excludes labels missing the population table. It need not select every label containing that table.

The result concerns the inference procedure. It does not assert unrestricted graph identifiability, efficient optimization across all topologies, or reliability for estimated gene trees. Exact decision uses compact rational semialgebraic domains in survival and inheritance coordinates. Compactness is essential to the converse for arbitrary images. For a nonclosed domain continuity gives the same supremum as its closure, so a missing boundary point may be invisible to every score.

## What the kernel verifies

* A rooted DAG has at most two parent slots per nonroot vertex. Pair survival and inheritance probabilities specify its coalescent recursion. The statements include normalization, projection of the first-pair law with arbitrary finite normalized completion marks, decreasing schedule, shared state count, arc order and rational polynomial evaluation.
* The zero-survival identification uses distinct terminal sample locations and at most two positive child arcs per vertex. Independent inheritance requires at most one positive parent slot wherever several positive child arcs meet. These conditions suffice for the direct weighted switch law.
* The image, profile and panel results apply to compact images without semialgebraic assumptions. The joint test assumes the existence of a finite readout law. The empirical theorem assumes convergence, equal row totals and absence of observations outside the population support.
* The certificate implication takes a covering family of boxes, a feasible lower witness and upper bounds on every box. The convergence statement uses maximum coordinate width. The formal bounds apply to the transformed parameter cube, including corner weights that do not sum to one.

## Interpretations and implementations

The continuous-time waiting laws, sampling consistency by projection of the finite coalescent generator and application of the strong law are manuscript arguments. The genealogy marks in Lean have conditional probability laws supplied as data. Lean does not construct the continuous-time process. The arithmetic and storage estimates, enumeration up to graph isomorphism, real quantifier elimination and branching algorithm are mathematical or executable applications of the proved statements. The exact grid routines and rational interval routines are Python programs. A finite tolerance certifies a range for the optimum and may leave candidate ties undecided.

[Verification](VERIFICATION.md) describes the independent checks and the proof dependency audit. The [statement table](theorem-map.tsv) maps the manuscript labels to the theorem names in Comparator. The library and Solution pass a declaration-level axiom audit. Separate exports of Challenge and Solution pass Comparator with Lean, nanoda and verified con-ron.
