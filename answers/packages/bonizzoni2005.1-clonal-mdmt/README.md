# Exact MDMT for a clonal subtree with a singleton spine

**Question:** [`bonizzoni2005.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), Bonizzoni–Della Vedova–Dondi (2005).
**Status:** exact restricted-class result; unrestricted MDMT complexity remains open.
**Formal status:** all 14 targets checked by the pinned Lean build, axiom audit, and Comparator with Lean and NanoDa.

## Result

Let a gene tree be a spine of `p` distinct singleton species ending in an
arbitrary binary clonal tree `T`, whose leaves all belong to one further
species. Optimize over **every** binary species tree on these labels and
every ancestor-preserving map with the label constraint, using the
equality-based duplication predicate. This is the convention used by the
source’s fixed-species dynamic program. The literal comparison of label sets
across unrelated gene nodes is a separate model, as described in [the source audit](AUDIT.md). The exact optimum is

\[
\operatorname{MDMT}_p(T)=\min_{0\le k\le p}\{k+F_T(k)\},
\]

where

\[
F_{(w,L,R)}(k+1)=\min\{w+F_L(k+1)+F_R(k+1), F_L(k)+F_R(k)\}.
\]

Leaves cost zero, and the zero-budget internal-node cost is
`w + F_L(0) + F_R(0)`. The algorithm uses `O((p+1)|V(T)|)` arithmetic
operations and returns an optimal map in a canonical caterpillar species
tree. It permits arbitrary nonnegative integer duplication weights within
the clonal subtree; spine weights remain one.

The strongest consequences are:

- **All positive-weight clonal shapes:** when `p ≥ height(T)`, the optimum
  is exactly `height(T)`.
- **Every perfect-tree height and spine length:** for a perfect unit-weight
  clonal tree of height `h`, the optimum is
  `min(p,h) + 2^max(h-p,0) - 1`.
- **Unbounded separation from LCA optimization:** at `p = h`, MDMT costs
  `h`, whereas the best conventional LCA reconciliation costs `2^h − 1`.
  This exponential term is in the number of species; the gene tree has
  `2^h+h` leaves.

The primitive Lean model includes binary species and gene trees, node paths,
labels, weak maps, leaf normalization, every-map lower bounds, and an actual
canonical species-tree construction. The reduction to the recurrence is
proved inside the draft; it is not assumed as a hypothesis.

## Files

- [`docs/paper.pdf`](docs/paper.pdf) and [`docs/paper.tex`](docs/paper.tex):
  five-page draft and full proof, with a numbered-result correspondence table.
- [`algorithm/mdmt.py`](algorithm/mdmt.py): standard-library exact solver;
  outputs the species tree, gene tree, optimal cost and complete node map.
- [`lean/ClonalMDMT/`](lean/ClonalMDMT/): primitive definitions and proof drafts.
- [`lean/palomar/ClonalMDMT/`](lean/palomar/ClonalMDMT/): independent Challenge,
  exact matching Solution, 14 Comparator targets, and v0.4 metadata.
- [`checks/verify.py`](checks/verify.py): independent optimization over all
  weak maps for each small binary species topology; direct output validation.
- [`checks/results.json`](checks/results.json): computational receipt.
- [`AUDIT.md`](AUDIT.md): scope, source interpretation and remaining obligations.
- [`SUBMISSION.md`](SUBMISSION.md): reproducibility and Palomar handoff.

## Run the algorithm

The JSON clonal tree uses `null` for a leaf and `[weight,left,right]` for an
internal node. This example is a perfect clonal tree of height two, with two
singleton species on the spine:

```sh
python algorithm/mdmt.py checks/example.json
python checks/verify.py
python lean/scripts/sync_package.py --check
python checks/static_audit.py
```

The example returns MDMT cost `2`; the best LCA cost is `3`.

## Verification boundary

Independent finite checks pass for 1,040 fixed-species optimizations across
100 unweighted and 108 nonuniform-weight instances, plus 81 perfect-tree
parameter pairs and all unordered clonal shapes through nine leaves for
height saturation. Every returned map is checked for labels, valid target
nodes, ancestor preservation and objective value. These checks are not a
proof of the infinite statements.

Challenge definitions are copied verbatim from `Defs.lean`, and all 14
Challenge/Solution statements are generated from production theorem headers.
Only the Challenge has intentional proof placeholders. Lean/Mathlib are
pinned to `v4.37.0-rc1`, with the reference dependency manifest.

The formal checks cover the primitive map model, the exact restricted
optimum and companion inequalities. The source convention and general
complexity question are discussed in [the source audit](AUDIT.md).

## Sources and credits

The source question and event predicate are from
[Bonizzoni, Della Vedova and Dondi (2005)](https://doi.org/10.1016/j.tcs.2005.05.016).
The [author-posted version](https://www.academia.edu/14815572/Reconciling_a_gene_tree_to_a_species_tree_under_the_duplication_cost_model)
contains the mapping DP allowing both children to move into the same species
subtree. [Wu and Zhang (2011)](https://doi.org/10.1186/1471-2105-12-S9-S7)
discusses the mapping conventions; its biological duplication objective
must not be substituted for the equality-only event predicate used here.

The-Anh Vu-Le directed the work. OpenAI ChatGPT agents developed and
source-reviewed the proposed theorem, proof draft, algorithm and manuscript.
License: Apache-2.0, as in the parent repository.
