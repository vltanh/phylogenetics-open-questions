# Status: Partial

**Question:** `pomo.1` — accelerate PoMo by reducing the rate-matrix dimension or using a faster phylogenetic package.

## Established result

The supplied paper gives the exact sampled-emission rank `q + choose(q,2) min(N−1,k−1)` and a full-rank split witness. Consequently no universally likelihood-preserving finite-state or signed real linear representation on that same displayed split can use fewer than `q + choose(q,2)(N−1)` separator coordinates. This settles the exact universal state-reduction subproblem in the stated model class, including arbitrary rate reparameterization within that class.

## What remains open

The original question is broader than that subproblem. This package supplies no new faster propagation algorithm, runtime bound or practical implementation. It leaves open approximations, reductions for restricted summaries or datasets, exact speedups at unchanged state dimension, and representations outside a single linear separator on the given split. The sharp `k=N` threshold concerns iid sampling from one population, not an optimal tip count over arbitrary positive-branch trees.

The IQ-TREE implementation is existing work, not an accomplishment of this package: [Schrempf et al. (2016)](https://doi.org/10.1016/j.jtbi.2016.07.042) and [Schrempf et al. (2019)](https://doi.org/10.1093/molbev/msz043). Therefore the overall question is labeled **Partial**, despite the complete exact-minimality obstruction within the declared subproblem.

## Verification and formal boundary

Independent exact rank and determinant checks pass, with supplementary positive-edge CTMC pruning checks. The 16-target Lean development is a source-reviewed, uncompiled proof draft; no kernel, runtime axiom, Comparator, NanoDa or Palomar acceptance is claimed. The literal sampled-word matrix and finite-matrix obstruction are formalized. Finite-state phylogenetic pruning and the continuity/invertibility of CTMC transition matrices are cited background, rather than a formal graph/CTMC construction.

**Next mathematical target:** exploit PoMo's structured generator for a genuine faster algorithm while retaining the necessary state dimension, or obtain a rigorously controlled approximation. No such speed result is claimed here.
