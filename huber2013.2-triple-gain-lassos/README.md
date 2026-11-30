# Sparse three-taxon equidistant lassos

**Status: Partial.** This addresses `huber2013.2`, the higher-order lasso question in
Huber and Popescu's *Lassoing and corralling rooted phylogenetic trees* (2013).
The new result concerns subtree lengths on incomplete sets of taxa, with the
original proper equidistant rooted-tree convention.

The [draft paper](docs/paper.pdf) proves an exact characterization of **all
equidistant three-taxon lassos on an arbitrary given rooted topology**, a practical
recognition/reconstruction algorithm, and minimum-cardinality counterexamples to
the equivalence of weight and topology lassos at **every order `k ≥ 3`**.

## Results

For each observed triple, let `v` be its LCA and `u` the lower cherry LCA; put
`u = v` when the triple is unresolved. Its subtree length is

`h(u) + 2 h(v)`.

Build a directed multigraph on every interior vertex with one edge `v → u` per
observation. A cycle is balanced when it has equally many forward and backward
traversals. A loop is unbalanced; isolated vertices count as balanced components.

| Result | Consequence |
| --- | --- |
| Rank = number of interior vertices minus number of balanced components | A sparse triple family is an equidistant lasso exactly when every component contains an unbalanced cycle. |
| Unrestricted affine solution description | Every balanced component contributes one independent linear-kernel parameter; reconstruction also detects inconsistent observations. |
| Minimal full-rank families are unbalanced unicyclic spanning components | Every minimal triple lasso uses exactly as many observations as there are interior vertices. |
| Gain union-find plus standard matroid greedy | Select a minimum-weight basis from candidate observations; for nonnegative measurement costs this is a minimum-cost lasso when full rank is available. |
| Single-anchor classification | All triples containing a leaf determine the heights exactly when that leaf has at least three interior ancestors, or one ancestor has at least three children. Otherwise the linear observation map has a one-dimensional kernel. |
| Uniform binary separation | For `k = 3, n ≥ 5`, and `k ≥ 4, n ≥ 2k+3`, there are binary trees with a minimum-size `n−1` equidistant `k`-lasso that does not even corral the tree. |

Kernel dimensions describe unrestricted real height vectors. Intersecting an
affine fiber with the proper/nonnegative height constraints can reduce its
dimension at a zero-pendant boundary, even to a singleton. At a feasible point
with all edge lengths strictly positive, the local feasible dimension equals
the kernel dimension. The paper gives an exact five-leaf boundary example.

The uniform binary separation is a structural obstacle to transferring the original pairwise
theory: the four lasso notions coincide on binary trees for pairwise distances,
but this fails at every higher order, even with the smallest possible number of
observations. The general topological/weak characterization and unrestricted
equidistant characterization for `k ≥ 4` remain open here.

## Algorithm

`checks/gain_lasso.py` is a standard-library, exact-rational implementation.
It supports resolved and unresolved rooted triples, arbitrary nonzero two-term
coefficients, a verifiable spanning-forest certificate, reconstruction from
values, unrestricted affine ambiguity parameters, and minimum-cost basis selection.

```python
from fractions import Fraction
from checks.gain_lasso import RootedTree, analyze, minimum_weight_basis

tree = RootedTree((0, ((1, 2), (3, 4))))
triples = [(0, 1, 2), (0, 2, 4), (1, 2, 4), (1, 3, 4)]
rows = [tree.triple_row(a) for a in triples]
result = analyze(tree.internal, rows, [9, 11, 7, 7])
assert result['injective'] and result['consistent']
assert len(minimum_weight_basis(tree.internal, rows)) == 4
```

Graph recognition and value propagation take linear arithmetic time after LCA
queries. The implementation uses `O(n log n)` Euler-tour RMQ preprocessing and
constant-time LCAs. Weighted selection takes `O(m log m + m α(p))` arithmetic
operations. These are arithmetic-operation bounds, not linear bit-complexity
claims. Recovered heights must also satisfy the supplied tree's edge inequalities.

## Lean and exact scope

The [Lean draft](lean/TripleGain/Main.lean) is **source reviewed, uncompiled**.
No Lean kernel, Comparator, or NanoDa verification is claimed. The source contains
no proof placeholders or new axioms in the library or Solution. The independent
Challenge contains eight intentional target holes.

The formal core proves the complete kernel and affine-fiber theorem from an
explicit forest certificate. Parent steps must be actual observed rows, depth
strictly decreases, scales are nonzero and locally compatible, and every observed
edge stays within its declared component. The source proves propagation by depth
induction; it does not assume a rank or one-dimensional-kernel conclusion.

[LiteralTrees.lean](lean/TripleGain/LiteralTrees.lean) includes both actual finite
binary hierarchies, their eight weighted cuts, positive witness lengths, equal
root-to-leaf lengths, differing clusters, arbitrary-height row identities, and
literal cut-sum injectivity/ambiguity. It also proves arbitrary-anchor padding on
disjoint labels, including calibration observations and cardinalities. The
calibrated injectivity theorem has the published full-data calibration result as
an **explicit injectivity hypothesis**.

The general existence of spanning forests, the LCA interpretation for arbitrary
rooted trees, height-cone perturbation, cycle/basis classification, single-anchor
shape theorem, extraction of a calibration basis, and the published full-data
reconstruction theorem are paper-level mathematics outside the Lean target.
See [the exact theorem map](docs/FORMAL_ALIGNMENT.md). This distinction is repeated
in the paper and submission metadata.

## Verification

The [recorded exact checks](checks/observed-checks.json) passed:

- 108,086 sparse families, including all families on all 123 labelled binary
  shapes with three through five leaves and additional multifurcation samples;
- 1,163 independently computed edge-cut subtree identities;
- minimum-weight basis checks against exhaustive exact optimization on small cases;
- minimum-size binary triple counterexamples for 5 through 15 leaves;
- padded minimum-size counterexamples for orders 4 through 8, with explicit
  calibration bases and independent rational Gaussian elimination;
- a boundary example with a one-dimensional linear kernel but a singleton
  feasible fiber, checked using actual edge-cut subtree weights.

Run `python checks/verify.py`, `python checks/check_boundary.py`, and
`python checks/check_package.py`. No Lean command is run by these scripts. Rebuild the PDF with two `pdflatex` runs in `docs/`.

## Prior work and novelty

The [prior-work report](docs/PRIOR_WORK.md) distinguishes the new application from:

- Huber–Popescu's pairwise theory and repository PR #109 on `huber2013.1`;
- Pachter–Speyer's known `n ≥ 2k−1` full-data reconstruction theorem;
- Rubei's and Herrmann et al.'s complete-table recognition results;
- Dress–Huber–Steel's existing pairwise lasso matroid;
- Zaslavsky's classical gain-graph/frame-matroid rank and basis theory;
- Edmonds's standard minimum-weight matroid-basis greedy algorithm.

The contribution claimed is the exact sparse rooted-triple representation and
resulting constructive classification, the single-anchor specialization, and
the minimum-cardinality binary separation for every `k ≥ 3`. The broad catalogue
question is not claimed solved.

## Palomar submission

The project follows the `fischer2025-perfect.3-fixing-taxon-extremum` layout:
`docs/paper.tex` and PDF; a pinned Lean/Mathlib project; independent Challenge and
Solution; Comparator configuration; metadata; static alignment checks; and a
deterministic source archive. The ready-to-submit source bundle is
[`submission/palomar-source.zip`](submission/palomar-source.zip). The project path
is `huber2013.2-triple-gain-lassos/lean`. No external Palomar submission was made.

The result is an AI-assisted research draft. Independent agent review checked the
mathematics and source scope; no human review or proof elaboration is asserted.


## All-order fixed-topology rank theorem (November 30, 2026)

The new [rank addendum](docs/all_orders_rank_addendum.md) proves a uniform criterion for **arbitrary sparse k-subtree-weight families** on an arbitrary *fixed* unrooted or rooted equidistant topology. A concrete integer cut/height matrix has full column rank exactly when proper edge/height weights are determined. Gaussian elimination yields an exact polynomial fixed-tree recognition/reconstruction algorithm; its nullspace yields strictly positive rational ambiguity certificates. Minimum-cost maximum-rank acquisition is classical representable-matroid greedy. The five-target [Lean draft](lean/TripleGain/AllOrders.lean) and [Palomar supplement](lean/palomar/AllOrders/) cover the general linear-observation core. Topological and weak higher-order lassos remain open, so status stays **Partial**. Lean is source-reviewed, uncompiled.
