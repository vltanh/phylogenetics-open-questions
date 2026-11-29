# Quadratic quarnet-split reconstruction of trees of blobs

**Question:** `frohn2025.1`, also addressing the quadratic upper bound in `huber2025.2`.

The [paper](docs/paper.pdf) gives an adaptive algorithm reconstructing the tree of blobs of an arbitrary-level binary semi-directed phylogenetic network with **O(n²) quarnet-split queries and O(n²) time**, assuming constant-time access to exact oracle answers. An explicit, deliberately loose bound is **14n² queries**. Frohn et al. gave O(n³) and an Ω(n²) lower bound, so the proposed query order is optimal in their oracle model.

This is an AI-generated research draft requiring mathematical review. The statement uses the network conventions of [Frohn et al. (2025)](https://doi.org/10.1016/j.jcss.2025.103655), including suppression of one- and two-blobs. It is an exact-oracle reconstruction result. It does not supply a noisy-data estimator or charge the cost of estimating an oracle answer from biological data.

## What changes the complexity

1. At a centroid of arbitrary degree, query three incident branches at a time. A branch containing the entire insertion stem, or a strong stem edge, survives. At most two directions remain for exact classification.
2. After choosing an away direction, replace the discarded component by one representative taxon. Its cut persists after insertion, making substitution exact. With `t` active leaves, the next search state has `t' ≤ t/2 + 1`; a continuing state has `t ≥ 4`, hence `t' ≤ 3t/4`.
3. One round costs at most `3t` queries. The geometric potential gives at most `12k` calls to locate an insertion on `k` previous taxa.
4. Expand a weak stem using one-sided cut tests. If it has `s` edges, this costs at most `k(s+1)` calls. Every weak edge is then contracted. Internal-edge conservation bounds the total number contracted across all insertions by the number of insertions, yielding the quadratic total.

The level, number of reticulations, blob degree and taxon count are unrestricted.

## Precisely what Lean verifies

The proof library verifies the **certified search interface**, not a raw graph definition of a semi-directed network. Its inputs explicitly include the geometric consequences of the insertion-stem theorem and the exactness of edge classification. The complete network theorem is a paper deduction using Frohn et al.'s Theorem 2, Lemma 3 and the persistent-cut substitution argument. The graph model, the network-to-interface instantiation, and weak-subtree traversal are **not formalized** here. The package must not be described as a complete Lean proof from network definitions.

The formalization nevertheless verifies the executable branch reduction and recursive search, including the returned answer and termination; it does not merely check the final complexity arithmetic. All the following statements match the corresponding numbered **interface** results in the paper.

| Paper result | Lean declaration |
| --- | --- |
| Tournament certificate | `BlobQueries.tournament_certificate` |
| Persistent-cut forcing gives tournament responsiveness | `BlobQueries.responsive_of_cut` |
| Exact compressed universal cut test | `BlobQueries.compressed_test_iff` |
| Three-quarter contraction | `BlobQueries.compressed_size_contraction` |
| Correct local search step | `BlobQueries.compressed_localStep_sound` |
| Correct terminating search with ≤12t calls | `BlobQueries.linear_search` |
| Internal-edge conservation | `BlobQueries.ledger_conservation` |
| Total actual stage calls ≤14n² | `BlobQueries.quadratic_reconstruction_budget` |

There are no proof placeholders or additional axioms in the library or Solution. Only the independent Challenge contains intentional `sorry` placeholders. The proofs use Lean's standard library; Mathlib is not required for the proofs. Lean is pinned to `v4.37.0-rc1`.

On a fresh package copy, Comparator accepted all eight statements, checked the permitted-axiom list, and passed both Lean's kernel and the independent NanoDa kernel. The [local report](checks/comparator-local.json) records `sandboxed: false`: the workspace cannot create Bubblewrap's network namespace, so this diagnostic used Comparator's documented `--inadvisably-no-sandbox` mode. This result does not claim sandboxed execution.

## Reference implementation

[`checks/reconstruct.py`](checks/reconstruct.py) implements the compressed centroid algorithm using only a callable quarnet-split oracle. Leaves have distinct nonnegative integer labels; internal nodes have negative labels. An oracle returns either `None` or an unordered split represented by `frozenset((frozenset(pair1), frozenset(pair2)))`.

```python
from reconstruct import Reconstructor

solver = Reconstructor(oracle)
tree = solver.reconstruct(range(n))
print(solver.calls, solver.contractions)
```

[`checks/verify.py`](checks/verify.py) compares the output with independently computed common splits on 206 exact tree-family oracles. This includes all single trees and pairs through five taxa and selected larger families. The largest observed query count is 21. These are implementation checks, not evidence replacing the unrestricted proof or a biological-data benchmark.

## Reproduce

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_package.py
lake comparator --config=palomar/BlobQueries/comparator.json
cd ..
python3 checks/verify.py
cd docs
tectonic paper.tex
```

Comparator needs `nanoda_bin` on `PATH` and a working Bubblewrap installation for its default sandboxed mode. `latexmk -pdf paper.tex` is an alternative on a complete TeX installation. The Palomar directory contains an independent Challenge, a Solution restating its statements, Comparator configuration, and metadata. Submit this directory's `lean/` project path, with the **interface-only formalization scope** in the metadata preserved. Preparing these files does not constitute a Palomar submission or external review.

## Remaining work

The mathematical draft claims the unrestricted quadratic oracle result. Independent review should especially examine preservation under boundary compression. Full formalization still needs a semi-directed network model, the published stem/side-test theorems, the pendant-cut substitution bridge, centroid existence, and the graph-level expansion/update implementation. Robustness to noisy or inconsistent oracle answers is separate work.

## Credits and license

The-Anh Vu-Le directed the project. OpenAI Codex agents developed the argument, Lean proof, code, and draft. No person has checked the proof line by line. Apache-2.0, following the repository license.
