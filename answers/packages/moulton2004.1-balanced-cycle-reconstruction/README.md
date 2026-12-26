# Balanced cycle reconstruction in evolutionary probability spaces

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The maximum ranges over balanced covers of the tree's leaf labels with zero total charge. The stability inequality compares points on the model, including different topologies. This uses a finite abelian alphabet and a shared nontrivial Fourier eigenvalue per edge. The binary matching simplification need not hold for multistate JC.

**Partial result.** This package handles the equal-rate finite-abelian-group models, including Jukes–Cantor, for arbitrary finite trees and edge parameters in `[0,1]`. General reversible rate matrices remain open in this investigation.

## Result

Let `p[i,j]` be the product of edge parameters along the path between labels `i,j`. For a charge vector `g` with total zero, let `Q_g` multiply the parameter of each edge whose descendant charge sum is nonzero. Then

`Q_g² = max over balanced cycle covers σ of product_i p[i,σ(i)]`.

A cover is balanced when each cycle has zero total group charge. The proof constructs one: recursively concatenate the unresolved child words, closing a word as a cycle whenever its charge becomes zero. Every active cut is crossed exactly twice and every inactive cut zero times. Thus the theorem includes saturation (`r=0`) and edge contraction (`r=1`). The submitted statement does not assume a realizing cover.

For two model points with the same `n≥2` labels, the associated Fourier coordinate obeys

`|Q_g − Q'_g| ≤ (n/2) max_ij |p[i,j] − p'[i,j]|`.

The argument works across different tree topologies. A star family shows the coefficient is sharp for every `n≥2` already within the fixed four-state Jukes–Cantor alphabet. An exact subset algorithm evaluates a fixed `k`-label marginal coordinate in `O(k²2^k + 3^k)` arithmetic operations. It supplies a transparent small-marginal evaluator; it is not an improvement to the known polynomial algorithms that reconstruct a tree from exact pair data.

The four-state example in the paper demonstrates why the known binary matching formula alone is insufficient: the best balanced pairing scores `1/256`, while a balanced four-cycle attains `Q_g² = 1/16`.

## Prior work and novelty boundary

The Fourier edge-product parametrization is classical (Sturmfels–Sullivant, building on Evans–Speed and Székely–Steel–Erdős). The binary Ising matching formula is also known (Bresler–Karzand; Nikolakakis–Kalogerias–Sarwate). These are **answered in the literature and are not claimed as new**. The proposed contribution is the arbitrary-abelian-group equal-rate cycle-cover extension and its explicit stability analysis. See [the literature audit](docs/literature-audit.md) for sources, repository exclusions and limitations.

## Deliverables

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Concrete definitions](lean/BalancedCycles/Defs.lean), Boolean-word lemmas, recursive routing, product expansion and maximum theorem.
- [Formal scope](docs/formal-scope.md), with precise interpretation boundaries.
- Independent [exact checker](checks/verify.py), also providing the subset algorithm, and [recorded results](checks/results.json).
- Standalone [Palomar Challenge](lean/palomar/BalancedCycles/Challenge.lean), matching Solution, comparator, metadata, pinned dependencies and axiom audit.
- [Submission instructions](SUBMISSION.md) and [status](STATUS.md).

## Verification

The exact checks compare recursive routing and subset dynamic programming with exhaustive enumeration. They test boundary weights and stability across topologies.

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge.py --check
cd docs
latexmk -pdf paper.tex
```

See [local verification](SUBMISSION.md).
