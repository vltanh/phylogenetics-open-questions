# Recovering shortcuts from hardwired clusters and a sharp temporal degree bound

**Partial answer to `asano2012.5`.** For reduced time-consistent tree-child networks on a common label set, an upper bound $D$ on hybrid outdegree guarantees separation by hardwired multiset RF uniformly over finite label sets exactly when $D\le 1$. Without a degree bound, forbidding arcs between hybrids suffices. The collision for $D=2$ has exactly two parents per hybrid. On classes with path-cluster comparability, separation is equivalent to preservation of shortcuts by every label-preserving order isomorphism. A rule using marked vertices recovers shortcuts from the order.

An internal vertex needs a tree child and can have other children. The temporal model allows successive hybrid events at equal times. In that model the degree threshold is sharp. A positive time increment between successive hybrid events precludes arcs between hybrids. Choosing biological restrictions and a time resolution appropriate to a particular history remains open.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Reconstruction](solve.py) · [Tests](check.py) · [Lean statements](lean/palomar/RFOrder/Solution.lean)

## Why the time convention matters

A hybrid with a tree child can have an additional hybrid child. In the diagram in Theorem 1, an arc into the lower hybrid can come from either parent of the upper hybrid. Each choice follows an existing path, so the set of leaves below every vertex stays the same. The parents of the labelled leaves distinguish the networks. Requiring a tree step between successive hybridizations excludes the obstruction and guarantees separation.

## Reconstructing arcs

Supply the multiset of reachable leaf sets in `rows`, with a row per vertex. Under Corollary 6, `solve.py` returns arcs between vertices identified by a sorted cluster and its rank among equal clusters. Use `"shortcuts": false` for the semi-regular class. These are reconstruction procedures for inputs satisfying the stated conditions. Neither mode certifies that a multiset is realizable.

```sh
echo '{"rows":[["a","b"],["a","b"],["a"],["b"],["b"]]}' | python3 -B solve.py
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The executable tests check the temporal witness, the network with overlapping cycles and exhaustive small rooted DAGs. They compare all arcs under the cluster-rank identification. The [published results](../asano2012.5-cluster-identification/README.md) give the semi-regular and quasi-binary level-one theorems.

## Verification

Lean proves the metric identities for twice RF, order recovery and the shortcut criterion under path-cluster comparability, the marked reconstruction theorem and its cover-degree specialization. It proves the temporal threshold, including a concrete collision with binary hybrid indegrees. The overlapping-cycle illustration is checked by the Python tests. Biological interpretation is outside the formal statements.

The [Challenge](lean/palomar/RFOrder/Challenge.lean) contains independent statement placeholders for the [comparator](lean/palomar/RFOrder/comparator.json). The audit covers the library and Solution.

| Declaration in `RFOrderChallenge` | Manuscript |
|---|---|
| `nested` | Lemma 3, inclusion along paths |
| `strictRank` | Lemma 3, strict rank decrease |
| `inject` | Lemma 3, uniqueness of the code |
| `ranks` | Lemma 3, enumeration of fiber ranks |
| `matchCode` | Lemma 3, a counterpart for each code |
| `alignment` | Lemma 3, bijection matching codes |
| `readOrder` | Lemma 3, order from codes |
| `transport` | Lemma 3, order and leaf preservation |
| `coverArc` | Section 3, covers are arcs |
| `transferCover` | Corollary 4, invariance of covers |
| `transferToken` | Corollary 6, invariance of marks |
| `forced` | Corollary 6, marked vertices are shortcut endpoints |
| `smaller` | Theorem 5, decreasing induction measure |
| `criterion` | Theorem 5, incoming shortcut criterion |
| `shortcuts` | Theorem 5, induction on the target |
| `recover` | Theorem 5, recovery of all arcs |
| `symmetric` | Section 1, symmetry |
| `triangle` | Section 1, triangle inequality |
| `zeroCounts` | Section 1, equality of multisets |
| `mapPath` | Section 1, paths under an arc map |
| `isometric` | Section 1, invariance under isomorphism |
| `separate` | Theorem 5, marked recovery |
| `mainResult` | Corollary 6, marks from cover degrees |
| `semiRegular` | Corollary 4, shortcut-free case |
| `orderCode` | Lemma 3, invariance of ranks and clusters |
| `orderZero` | Lemma 3, order determines multiplicities |
| `exactTest` | Corollary 4, exact criterion for separation |
| `lastStep` | Lemma 2, last arc of a strict path |
| `witness` | Lemma 2, descendant reached by tree steps |
| `comparable` | Lemma 2, tree-child implies comparability |
| `clockPath` | Lemma 2, monotonicity of time |
| `temporalCover` | Lemma 2, shortcuts force adjacent hybrids |
| `unary` | Theorem 1, hybrid outdegree bound rules out stacks |
| `timedMetric` | Theorem 1, separation without adjacent hybrids |
| `collision` | Theorem 1, temporal collision |
| `threshold` | Theorem 1, necessary and sufficient degree bound |
