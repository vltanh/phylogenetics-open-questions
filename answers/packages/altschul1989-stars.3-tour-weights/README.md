# Choosing pair weights for tree alignment by tours and assignments

**Claimed · altschul1989-stars.3.** For a specified projected pair, a depth-first tour supplies feasible weights on any tree. The tour comes with an additive bound on how much the original circular program could improve it. When the other distances on the tour agree with a tight tree budget, the weights are optimal. For a binary tree we compute the best compatible tour closing with the target pair in O(n⁴) operations. On a star, two ordinary weighted assignments find the exact optimum of the original program in O(n³). [Original question, §7](https://doi.org/10.1137/0149012) · [Draft paper](docs/paper.pdf)

Altschul and Lipman supplied the path-capacity program and the half-integrality of star vertices. The binary algorithm specializes the published endpoint dynamic program for leaf ordering. The star algorithm uses opposite-side copies of the leaves to optimize the two possible positive target weights. [Original star lemma](https://doi.org/10.1137/0149012) · [Endpoint recurrence](https://people.csail.mit.edu/tommi/papers/BarGifJaa-ismb01.pdf)

The standard-library implementation exposes `star(n, costs, target, budget)` and `tree_tour(adjacency, costs, target, budget)`. The first returns the objective and pair weights, the second the best tour bound and a witnessing leaf order. The independent checker enumerated 180 small star programs and 105 binary-tree tour problems. Two gap-penalized Hamming examples show that either target weight can be strictly better. [Algorithms](checks/weights.py) · [Checks and usage examples](checks/verify.py)

**All ten unchanged targets pass** the pinned Lean 4.37.0-rc1 build, exact-target axiom audit and Comparator with NanoDa and Lean default kernels. The enforcing whole-library audit checks 32 declarations, including private/generated helpers, with only `propext`, `Quot.sound` and `Classical.choice`. All original definitions, theorem signatures and Challenge/Solution/configuration are preserved. The targets cover path accounting, the tour gap, endpoint concatenation, comparison at vertices, and capacity and reward in the star reduction. The paper supplies the tree combinatorics and uses the standard integrality of bipartite assignment. [Formal proofs](lean/TourWeights/Bounds.lean) · [Comparator](lean/palomar/TourWeights/comparator.json) · [Metadata](lean/palomar/TourWeights/formalization.yaml)


The tour guarantee is additive and depends on the incumbent budget and
path discrepancies; it can be loose. It bounds the gap to the best value
of the original weight program and does not identify the actual projected
cost of a particular optimal alignment. The concrete tree-tour and
assignment algorithms, their full correctness/refinement and complexity,
and the published integrality inputs are manuscript arguments beyond the
formal algebra core. This unpublished contribution remains **Claimed**.
[Source scope and measured checks](docs/VERIFICATION.md) ·
[Standalone reproduction](SUBMISSION.md).
