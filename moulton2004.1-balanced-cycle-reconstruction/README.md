# Balanced cycle reconstruction in evolutionary probability spaces

**Partial — source-reviewed Lean draft, uncompiled.** Addresses `moulton2004.1`, the connection between edge-product spaces and tree-indexed Markov processes. This package handles the equal-rate finite-abelian-group models, including Jukes–Cantor, for arbitrary finite trees and edge parameters in `[0,1]`. General reversible rate matrices remain open in this investigation.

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
- Standalone [Palomar Challenge](lean/palomar/BalancedCycles/Challenge.lean), matching Solution, comparator, metadata, pinned dependencies and prospective axiom audit.
- [Submission instructions](SUBMISSION.md) and [status](STATUS.md).

## Verification

The independent exact checks pass: 1,306 flow constructions, 61,094 balanced-cover comparisons, 1,306 boundary cases, 159 subset-DP comparisons and 1,302 cross-topology stability cases. Four groups are used (`Z₂`, `Z₃`, `Z₂×Z₂`, `Z₄`), with up to six labels. These checks support the proofs; they do not replace them.

The complete source proofs are drafts. **Lean compilation, kernel verification, an executed axiom audit, Comparator and NanoDa were not run.** Only the standalone Challenge has intentional proof placeholders. No external Palomar submission or independent human review is claimed.

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge.py --check
cd docs
latexmk -pdf paper.tex
```

Prospective formal checks are listed in `SUBMISSION.md`. The source layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.
