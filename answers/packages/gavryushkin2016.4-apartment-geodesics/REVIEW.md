# Review record

**Partial result.** Exact paths for pairs rejected by the spectral test remain open.

**AI reviewed and Lean verified.** The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The mathematical review checks the globally fixed graph-basis inner product, rank-one projector identity, equal-time gluing, feature lower bound, apartment lift, support recognition and caterpillar parent construction. The global lower bound proves optimality of a lifted chord without assuming apartment convexity.

The implementation streams the pair tables in two passes using `O(n²+mn)` storage. It canonicalizes equal-time refinements before extracting clades, so redundant zero-length resolutions do not obstruct recognition.

The Lean graph proofs use Mathlib connectivity, acyclicity, finite edge cardinalities, unordered-edge equality and finite minima. The synchronization check compares the target signatures and the standalone proof replay.

## Generalized flag-certificate extension

The downset formula expresses each threshold subspace using the endpoint flags, independently of the adapted basis. Lemma 9 and Theorem 11 treat tied refinements and test whole eigenvalue blocks. Existence of a minimizing geodesic turns failure of the equality criterion into a strict lower bound.

The exact tests in `checks/flags_results.json` compare coordinate prefixes against independently enumerated small set partitions and reconstructed path points against spectral projectors. They include changed bases, relabelings, tied refinements, larger trees and crossing quartets. Lean proves the dimension of the partition difference span by an explicit collapse map and rank-nullity.

The exact five-taxon counterexample in the source audit and regression tests shows why diagonal projection need not give a retraction for an arbitrary adapted basis. The retraction and mean theorems require the graph-apartment hypotheses.

`checks/results.json` records the recognition, caterpillar, spectral and path checks.

## PDF and archive review

The manuscript review dated November 29, 2026 covers the flag-certificate section and examples.

The v0.4 metadata validates against the schema. `checks/make_submission.py --check` compares the archive and manifest with the package sources.
