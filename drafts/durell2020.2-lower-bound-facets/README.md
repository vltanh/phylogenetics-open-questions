# Lower coordinate facets of BME network polytopes

Question **`durell2020.2`**, from Durell and Forcey (2020), Section 6 / Theorem 6.2.

## Result

For **every N ≥ 5 and every 0 ≤ k ≤ N − 4**, each inequality `x_ij ≥ 0` defines a
facet of `BME(N,k)`. The face dimension is `binom(N,2) − N − 1`.
The exception `N=4, k=0` has a lower face that is a vertex of a triangle.
The tree endpoint `k=N−3` has the already known, different lower bound `x_ij ≥ 1`.

The new argument proves a uniform statement: a concrete family of one-four-cycle
networks has **exactly** the affine normals given by row sums and the distinguished
zero coordinate. Pendant-cherry extension preserves this complete certificate.
The proof uses a six-variable linear calculation on four labels. Published nesting
of the normalized BME polytopes then transfers the facet to every smaller bridge count.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Main real-coefficient certificate](lean/LowerFacets/Main.lean).
- [Actual coordinate/dot-product bridge](lean/LowerFacets/Coordinates.lean).
- [Uniform lifting proof](lean/LowerFacets/Lifting.lean).
- [Independent Palomar Challenge](lean/palomar/LowerFacets/Challenge.lean),
  [Solution](lean/palomar/LowerFacets/Solution.lean),
  [metadata](lean/palomar/LowerFacets/formalization.yaml), and
  [comparator configuration](lean/palomar/LowerFacets/comparator.json).

## Verification status and exact scope

**Hand proof and source-reviewed Lean draft; Lean compilation has not been run.**
There is no claim of kernel verification, Palomar acceptance, or independent human review.
The solution/proof files contain no `sorry`, `admit`, custom axioms, or unsafe shortcuts.
Only the six independent Challenge targets contain intentional proof placeholders.

The principal theorem is proved on explicitly defined real weighted points, not on
an abstract family assumed to have the desired facet rank. It includes the nine
five-leaf base vectors; the actual pendant-cherry coordinate expansion; its exact
objective pullback; the induction for all leaf counts; and independence of the
normal parameters. Conventional finite-dimensional linear algebra converts this
normal certificate to the affine-hull/dimension formulation.

The paper's graph-facet corollary also uses two clearly identified bridges:

1. Every base vector and expansion is realized by a binary level-1 network with one
   four-cycle. The paper proves the graph operation, bridge-count increase, circular-
   adjacency preservation and factor-of-two coordinate change explicitly; the exact
   checker independently constructs these graphs.
2. Durell–Forcey's published Theorems 5.7 and 5.8 give nesting and affine dimension
   of arbitrary BME network polytopes. Their general graph theory is not reimplemented
   or assumed as a new Lean axiom.

The five-page PDF was rendered and visually checked. See [SUBMISSION.md](SUBMISSION.md)
for validation commands and the remaining compilation/comparator gate.

## Reproduction

Run from this directory:

```sh
python checks/verify.py
python checks/audit.py
```

The exact checker verifies all nine graph-derived base vectors, affine base rank 4,
rank 5 for the six-variable local system, expanded affine dimensions 8, 13 and 19
at 6, 7 and 8 leaves, and 162 independent graph/coordinate expansion comparisons.
It uses Python's rational arithmetic and standard library only. These checks are
supplementary; the argument is uniform in N and does not infer a theorem from a census.

To compile when the pinned Lean environment is available:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The project pins Lean and Mathlib to `v4.37.0-rc1`, following the requested reference
layout. The provided axiom audit and Palomar comparator must still be run before
calling the formalization kernel checked.

## Source and novelty audit

- Durell, C.; Forcey, S. *Level-1 phylogenetic networks and their balanced minimum
  evolution polytopes*, J. Math. Biol. 80 (2020), 1235–1263.
  [DOI](https://doi.org/10.1007/s00285-019-01458-w),
  [author PDF](https://sforcey.github.io/sf34/bme_nk_paper1.pdf).
  Theorem 6.2 and its following discussion ask whether the lower faces are facets;
  only the intermediate case `N=5,k=1` is established there computationally.
  Theorem 5.7 nests `2^(N−3−k) BME(N,k)`; dividing all polytopes by `2^(N−3)` gives
  exactly `2^(-k-1) BME(N,k+1) ⊆ 2^(-k) BME(N,k)` used here.
  Theorem 5.8 gives dimension `binom(N,2)−N` and row sums `2^(k+1)`.
- Forcey, S.; Scalzo, D. *Galois connections for phylogenetic networks and their
  polytopes*, J. Algebraic Combin. (2021).
  [DOI](https://doi.org/10.1007/s10801-020-00974-z).
  Confirms the same normalized nesting convention and related facet questions.
- Targeted primary-literature searches on 29 November 2026 found no later resolution
  of this lower-coordinate-facet conjecture. This is a novelty check, not a guarantee
  of exhaustive bibliographic coverage.

Older discrete-geometry candidates were screened first. `asano2012.6` minimum spread
was rejected as already known NP-hard in a 2012 author-community discussion via the
k-consecutive-ones problem. The bounded-indegree isomorphism conjecture
`cardona2014.2` remained unresolved after initial analysis; no unsupported polynomial-
time claim was made. The facet question supplied a uniform, closed proof with a
finite starting certificate and therefore took priority for this package.

## Remaining work

The lower-facet proof has no unresolved mathematical case for `N≥5, k≤N−4`.
The remaining verification work is Lean compilation and the actual Palomar run.
General graph embeddings and the published BME nesting theorem are outside the Lean
model and disclosed above. The related upper two-split facet question `durell2020.1`
is not claimed as a result of this directory.
