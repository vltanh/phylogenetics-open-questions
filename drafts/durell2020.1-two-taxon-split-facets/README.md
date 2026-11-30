# Two-taxon split facets of BME network polytopes

Question **`durell2020.1`**, from Durell and Forcey (2020), Sections 6 and 8.

## Complete classification

For **every N ≥ 4 and every 0 ≤ k ≤ N − 3**, the two-taxon split face
`x_ij = 2^k` of `BME(N,k)` is a facet **if and only if k < N − 3**.

| Bridge count | Face dimension | Facet? |
|---|---:|---|
| `0 ≤ k ≤ N−4` | `binom(N,2)−N−1` | Yes |
| `k=N−3` | `(N−1)(N−4)/2` | No; codimension `N−2` |

At `N=4,k=0`, the upper face is an edge of the STSP triangle. At the tree endpoint,
the face consists precisely of trees with the specified cherry; contraction of that
cherry identifies it affinely with the tree BME polytope on one fewer leaf.
The conjecture's previously open range is `N≥6, 1≤k≤N−4`.

The two-taxon split inequality is exactly the coordinate bound: with normalized
row sums two, the cut sum for `{i,j}|rest` is `4−2y_ij`, so its bound `≥2` is
equivalent to `y_ij≤1`, or `x_ij≤2^k`.

The new argument proves that a concrete family of one-four-cycle networks has
**exactly** the affine normals given by row sums and the distinguished coordinate.
Pendant-cherry extension preserves this complete certificate. The local lifting
calculation involves six coefficients on four labels. Published nesting transfers
the facet from `k=N−4` to every smaller bridge count.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Main real-coefficient certificate](lean/UpperFacets/Main.lean).
- [Actual coordinate/dot-product bridge](lean/UpperFacets/Coordinates.lean).
- [Uniform lifting proof](lean/UpperFacets/Lifting.lean).
- [Independent Palomar Challenge](lean/palomar/UpperFacets/Challenge.lean),
  [Solution](lean/palomar/UpperFacets/Solution.lean),
  [metadata](lean/palomar/UpperFacets/formalization.yaml), and
  [comparator](lean/palomar/UpperFacets/comparator.json).

## Verification status and exact scope

**Hand proof and source-reviewed Lean draft; Lean compilation has not been run.**
There is no claim of kernel verification, Palomar acceptance, or independent human review.
The solution/proof files contain no `sorry`, `admit`, custom axioms, or unsafe shortcuts.
Only the six independent Challenge targets contain intentional proof placeholders.

The principal theorem is proved on explicitly defined real weighted points. It
includes the nine five-leaf base vectors, the actual pendant-cherry expansion and
its objective pullback, the complete affine-normal induction for all `N≥5`, the
normal common value `2Σf+t`, and independence of the normal parameters.
The affine-hull and dimension formulation uses conventional finite-dimensional
linear algebra applied to that complete certificate.

The graph-facet corollary additionally uses the following explicit hand proofs
and published background:

1. Every base vector and expansion is realized by a binary level-1 network with one
   four-cycle. The paper proves bridge counts, possible circular adjacency and the
   factor-of-two coordinate change; exact graph and circular-order checks support it.
2. Durell–Forcey's Theorems 5.7 and 5.8 give normalized-polytope nesting and dimension.
3. Three explicit four-leaf tour vectors settle `N=4,k=0`; cherry contraction gives
   the tree-endpoint dimension. General graph embeddings and this contraction
   characterization are not implemented as a separate Lean graph library.

No custom Lean axioms replace these bridges. A second agent independently checked
all nine base vectors, the displayed elimination identities, the lift, the original
normalization/nesting, the four-leaf case and the tree-endpoint argument.

This package is standalone. It shares the same proven local lifting algebra with
the companion [lower-face question](https://github.com/vltanh/phylogenetics-open-questions/pull/78),
but has its own base family, complete proof modules, paper, checks and Palomar definitions.
It has no imports from or dependency on that package.

## Reproduction

Run from this directory:

```sh
python checks/verify.py
python checks/audit.py
```

The exact checker verifies nine graph-derived base vectors and independently
reconstructs each from two consistent circular orders; base affine rank 4; the four
displayed elimination identities; local lifting rank 5; expanded affine dimensions
8, 13 and 19 at six, seven and eight leaves; 162 graph/coordinate expansion
comparisons; and both four-leaf boundary face dimensions. It uses Python's
standard-library rational arithmetic. These checks supplement the uniform proof.

To compile when the pinned environment is available:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. See [SUBMISSION.md](SUBMISSION.md)
for the remaining compilation, axiom-audit and comparator gate. The paper PDF was
rendered and visually inspected; the package has not been submitted to Palomar.

## Source and novelty audit

- Durell, C.; Forcey, S. *Level-1 phylogenetic networks and their balanced minimum
  evolution polytopes*, J. Math. Biol. 80 (2020), 1235–1263.
  [DOI](https://doi.org/10.1007/s00285-019-01458-w),
  [author PDF](https://sforcey.github.io/sf34/bme_nk_paper1.pdf).
  The discussion after Theorem 6.1 and Section 8 conjecture the result for every
  `k<N−3`; Theorem 7.1 gives the nine-vertex base face at `N=5,k=1`.
  Theorem 5.7 nests `2^(N−3−k) BME(N,k)`; a common rescaling yields precisely
  `2^(-k-1) BME(N,k+1) ⊆ 2^(-k) BME(N,k)` used here.
  Theorem 5.8 gives dimension `binom(N,2)−N` and row sums `2^(k+1)`.
- Forcey, S.; Scalzo, D. *Galois connections for phylogenetic networks and their
  polytopes*, J. Algebraic Combin. 54 (2021), 173–203.
  [DOI](https://doi.org/10.1007/s10801-020-00974-z).
  Restates the intermediate two-taxon split-facet conjecture and normalized nesting.
- Targeted primary-literature searches on 29 November 2026 found no later resolution;
  a separate GitHub PR search for `durell2020.1` found no existing submission before
  this work. These checks do not guarantee exhaustive bibliographic coverage.

## Remaining work

No mathematical case is left unresolved in the stated classification for `N≥4`.
The remaining verification work is Lean compilation and the actual Palomar run.
The formal boundaries above apply to the graph consequence and endpoint cases.
The lower-coordinate question is not a result of this directory.
