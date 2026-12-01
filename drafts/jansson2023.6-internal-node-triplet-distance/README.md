# Rooted triplet distance in O(n + q1 q2)

**Question:** `jansson2023.6`, asked in the 2019 conference and 2023 journal
versions of Jansson--Mampentzidis--Sandhya, *Building a small and informative
phylogenetic supertree* ([source](https://doi.org/10.1016/j.ic.2023.105082)).

This draft gives the requested **O(n + q1 q2) time and space** algorithm for
arbitrary rooted phylogenetic trees, including multifurcations. Here `n` is the
common leaf count and `q1,q2` count internal vertices, including the roots.
The result also computes all five agreement categories, every fixed parametric
triplet distance, and triplet weights of the form `w[a]*w[b]*w[c]`.

The argument compresses the published Bansal--Dong--Fernandez-Baca counting
formulas. Every leaf contributes to one immediate-parent-pair cell. Two subtree
passes recover all internal-cluster intersection moments. Every singleton-child
term in the count formulas is zero, so the computation only visits internal
vertices and internal edges. Each of the three counting passes has exactly
`(2*q1-1)*(2*q2-1)` counted blocks.

## Paper and implementation

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Reference implementation](triplet_distance.py): rooted Newick input, exact
  integers, optional nonnegative integer taxon weights, all five output counts.
- [Independent checks](checks/verify.py): literal ancestor-chain comparisons,
  unrestricted multifurcating-tree enumeration, and a separate three-matching
  count of common fan triplets.
- [Research and source audit](RESEARCH.md), [formal scope](VERIFICATION.md), and
  [submission instructions](SUBMISSION.md).

Example:

```sh
python triplet_distance.py examples/first.nwk examples/second.nwk
python triplet_distance.py examples/first.nwk examples/second.nwk \
  --weights examples/weights.json
python checks/verify.py
python lean/scripts/source_audit.py
python checks/package.py --check
```

The RAM theorem assumes common integer labels or a supplied label
correspondence. The Newick parser uses ordinary hash maps for strings. Arbitrary
independent triplet weights are outside the product-weight result. For the
ordinary distance alone, one mixed-count pass can be omitted; the supplied
program computes every category.

## Mathematical and formal status

The mathematical answer remains **Claimed**. The pinned Lean build passed,
and Comparator accepted all 19 original targets in both Lean and NanoDa.
The dependency audit checked 188 library and Solution declarations and found
only the permitted standard Lean axioms. The reproduction commands and
verification scope are recorded in [VERIFICATION.md](VERIFICATION.md).

The Lean project proves the new dense-to-sparse counting transformations on
actual finite leaf sets with arbitrary rational weights, the parent-cell
compression identity, and the exact finite loop bound. The published LCA
counting interpretation and standard postorder traversal are explicitly cited
background. There are no custom axioms encoding those results. The Python
parser and array program are independently tested, not extracted from Lean.
The paper gives exactly this boundary; it does not claim an end-to-end verified
Newick executable.

The independent Challenge imports only Mathlib. Its definitions and theorem
signatures agree exactly with the Solution after namespace normalization. The
Solution contains the canonical proof scripts, rather than assuming the
candidate algorithm's correctness as a premise.

## Checks completed

- Every pair of rooted trees through five leaves: **56,389 pairs**, including
  all 236 five-leaf multifurcating trees.
- **350** random weighted pairs through 18 leaves, including zero weights,
  compared with direct triplet enumeration and the independent fan algorithm.
- **500** arbitrary cell matrices for the independent three-matching identity.
- A **100,000-leaf star** uses three internal counting blocks.
- Source/interface, metadata, archive/hash and visual PDF checks are recorded
  in `VERIFICATION.md`.

The tests support the reference program. The general proof is the counting
argument in the manuscript, with the new transformations represented in Lean.

## Layout

`docs/` holds the manuscript; `lean/TripletDistance/` the proof library;
`lean/palomar/TripletDistance/` the independent Challenge, Solution, Comparator
configuration and registry metadata; `checks/` the exact checks and reproducible
archive builder. The Palomar project path is
`jansson2023.6-internal-node-triplet-distance/lean`.

The-Anh Vu-Le directed the work. OpenAI Codex drafted the mathematics, code,
formalization and manuscript; separate agents reviewed the source and scope.
Apache-2.0, following the repository license.
