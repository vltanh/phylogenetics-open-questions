# Exact sparse insertion likelihoods on a fixed phylogeny

**Partial answer to `maple.3`.** The algebraic statements are AI reviewed and Lean verified.

MAPLE's authors asked for an efficient representation of inserted material and
an extension that accounts for insertion and deletion events. This directory
provides an exact sparse likelihood algorithm for **fixed trees, fixed model
parameters, and known column homology** under a single-origin indel model.
It does not implement an indel-aware MAPLE tree search.

## Result

A column present at `k > 0` leaves is evaluated on exactly `2k − 1` virtual nodes.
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

## Verification

The [paper](docs/paper.pdf) gives the [proofs and their Lean correspondence](docs/paper.tex). The [indexed implementation](checks/sparse_indel.py) uses exact rational arithmetic. The [finite verifier](checks/verify.py) compares the returned intensity with dense pruning and direct summation over origins.

The algebraic results cover exact summary preservation, support size, path regrouping and an operation budget for a supplied skeleton. Construction of the path index and runtime bounds are paper arguments. The tree, parameters and column homology are fixed.

The library and Solution build with Lean and Mathlib pinned to `v4.37.0-rc1`. The axiom audit permits only `propext`, `Quot.sound` and `Classical.choice`. The Challenge imports Mathlib and contains the deliberate proof placeholders. The Solution imports the proof library independently.

Start in the package directory.

```sh
python3 checks/verify.py
python3 checks/verify_sources.py
cd lean
lake exe cache get
lake build
lake env lean scripts/AuditAll.lean
lake env lean scripts/Audit.lean
```

The first audit rejects unexpected dependencies throughout the library and Solution. The second lists the axioms of the registered implementation theorems.

Comparator and NanoDa require separate execution with their sandbox prerequisites. From `lean/`, run the following command.

```sh
lake env lake comparator --config=palomar/SparseInsertion/comparator.json
```

## What remains

The original question still needs homology inference or reliable anchored
insertion coordinates, correlated long-indel models, treatment of uncertain
absence calls, efficient updates during topology/parameter changes, and
integration and benchmarking in MAPLE/CMAPLE. Single-origin independent columns
do not model recurrent creation of the same homology character. The prototype
uses exact rational arithmetic for verification and makes no pandemic-scale
runtime claim.
