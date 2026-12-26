# Exact sparse insertion likelihoods on a fixed phylogeny

**Status: Partial — question `maple.3` remains open.**

MAPLE's authors asked for an efficient representation of inserted material and
an extension that accounts for insertion and deletion events. This directory
provides an exact sparse likelihood algorithm for **fixed trees, fixed model
parameters, and known column homology** under a single-origin indel model.
It does not implement an indel-aware MAPLE tree search.

## Result

A column present at `k` leaves is evaluated on exactly `2k − 1` virtual nodes.
The calculation includes every possible insertion origin and the likelihood of
all absent leaves outside the virtual tree. It supports nonstationary,
state-dependent substochastic edge kernels; zero entries and singular matrices
are allowed. It uses no matrix inverses.

For `n` total tree nodes and `d` live character states:

| Work | Arithmetic cost |
| --- | --- |
| Shared fixed-tree preprocessing | `O(n d³ log n)` |
| Index storage | `O(n d² log n)` |
| One sparse column with `k` observed residues | `O(k d³ log n)` |
| Singleton column after preprocessing | `O(d)` |
| Dense full-tree alternative | `O(n d²)` per column |

With a fixed nucleotide alphabet, the sparse query cost is `O(k log n)`.
These are arithmetic-operation bounds, not bit-complexity or numerical-error
bounds. Rebuilding after topology or kernel changes is outside the query bound.

The model includes the finite endpoint representation of PIP, after integrating
insertion positions along each branch. PIP, stochastic Dollo models, tree
contraction, missing-data compression, and ancestor indexing are established
prior work. The contribution is their exact combination for sparse insertion
queries, with a source-sensitive contraction proof and implementation. See the
[literature audit](RESEARCH.md) for the novelty boundary.

## Contents and verification

- [Draft paper](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact rational algorithm](checks/sparse_indel.py).
- [Independent checks](checks/verify.py), using both a full-tree recursion and
  explicit summation over all possible origin nodes.
- [Lean definitions](lean/SparseInsertion/Defs.lean) and
  [proof draft](lean/SparseInsertion/Main.lean).
- Palomar Challenge, Solution, comparator configuration, and metadata under
  `lean/palomar/SparseInsertion/`.

The proof draft was reviewed at source level. **Lean was not compiled, and no
kernel verification is claimed.** The numbered paper statements correspond to
the following declarations:

| Paper | Lean declarations |
| --- | --- |
| Theorem 1: full compiler correctness | `compile_correct` |
| Theorem 2: exact support and skeleton size | `compile_tips`, `compile_nodes`, `compile_empty_nodes` |
| Theorem 3: path grouping and ancestor birth transport | `pathTransfer_correct`, `pathTransfer_append`, `pushSource_correct`, `sourcePath_correct`, `pathTransfer_chunks`, `selectedChunks_bound` |
| Proposition 4: query-budget identity | `virtual_query_budget` |

The Lean model proves the full-tree compiler and algebraic path/source regrouping.
The `O(k log n)` implementation additionally uses standard LCA and binary-lifting
primitives. Their implementation correctness and complexity are not formalized;
they are checked against independent exact oracles. CTMC integration, Poisson
normalization, and probability-measure constructions are also outside Lean.

Run the reproducible checks:

```sh
python3 checks/verify.py
```

Observed result: **1,064 exact nonempty-column comparisons and 20 exhaustive
visible-intensity checks passed.** A 128-leaf example with four observed residues
used seven virtual nodes and twelve matrix products. Cases include varying
alphabet sizes, state-dependent deletion, nonstationary and singular kernels,
zero-length transitions, and singleton supports.

For later compilation using the pinned Lean/Mathlib version:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

## What remains

The original question still needs homology inference or reliable anchored
insertion coordinates, correlated long-indel models, treatment of uncertain
absence calls, efficient updates during topology/parameter changes, and
integration and benchmarking in MAPLE/CMAPLE. Single-origin independent columns
do not model recurrent creation of the same homology character. The prototype
uses exact rational arithmetic for verification and makes no pandemic-scale
runtime claim.

The paper and proof draft were prepared with AI assistance and have not received
independent human review. The Palomar package is prepared for review; submission
and kernel verification have not been performed.
