# vaniersel2020.5 · Reconstructing unrooted networks from path multiplicities

Van Iersel, Moulton and Murakami asked whether recursive reconstruction is polynomial from shortest leaf distances at level one and path-length multisets at level two. **Both branches have polynomial algorithms.** The original model permits distinct bridges with the same taxon split. Mol previously obtained an O(n³D) algorithm for the multiset branch, where D is the largest number of paths recorded for one pair. [Original problem](https://doi.org/10.1016/j.aam.2020.102075) · [Mol's thesis](https://resolver.tudelft.nl/uuid:7b0f3919-0e78-4264-9e8f-028cf3fcde31)

This note gives a cubic shortest-only algorithm at level one. At level two, a linear scan over L expanded path occurrences followed by cubic reconstruction gives O(L+n³) word operations. Binary histograms can also be reconstructed and checked in polynomial bit time. Writing out every vertex requires additional time proportional to the output when the data use a succinct representation. [Manuscript](paper.pdf) · [LaTeX](paper.tex)

## What the counts identify

Let M be the total number of vertex-simple paths between a pair of leaves. It always factors into powers of two and three. The observable ν₂(M)+2ν₃(M) gives an additive tree pseudometric after doubling. Its positive edge lengths recover the ranks of the retained blobs and the number of two-port diamonds along each bridge. Subtracting the corresponding shifts from the shortest and longest distances gives the two extremal matrices of a reduced core. The [cubic extremal-distance algorithm](../huber2022.1-level-two-distance-reconstruction) reconstructs that core.

The count matrix alone has an exact characterization. Collapse ordinary zero-length tree regions and record labels, blob ranks, diamond run lengths, and the partition of ports by side at each theta. Two labelled networks have identical total counts if and only if these decorated trees agree. The second valuation ν₃ recovers the theta side partitions. It does not retain the order of ports along a side or around a cycle.

## Run the reconstruction

The public functions are in [reconstruction.py](reconstruction.py). Taxa are numbered 0 through n−1. Histograms and expanded lists use the strict upper triangle. The remaining positions can be `None`. The scalar matrices are full symmetric arrays.

```python
from reconstruction import (
    count_quotient, counts_from_quotient, from_histograms,
    from_occurrences, from_summaries, level_one,
)

# Two serial diamonds. A compressed result has a reduced adjacency list
# and one (first endpoint, second endpoint, number of diamonds) record.
result = from_histograms([[None, {7: 4, 8: 8, 9: 4}], [None, None]], check=True)
assert result.runs[0][2] == 2
assert len(result.expand()) == 10

# Recover the intrinsic count-only quotient without observing any lengths.
quotient = count_quotient([[1, 16], [16, 1]])
assert counts_from_quotient(quotient) == [[1, 16], [16, 1]]
```

- `level_one(shortest)` returns the graph or rejects an unrealizable shortest matrix at level one.
- `from_occurrences(matrix)` reads each expanded list once. Its entries can be iterators.
- `from_histograms(matrix)` accepts a separate positive frequency for each distinct positive length.
- `from_summaries(shortest, longest, rank)` returns the compressed graph for promised input. Each rank entry is ν₂(M)+2ν₃(M). Run lengths can be arbitrarily large Python integers.
- `check=True` on either multiset API checks every reconstructed coefficient. This option uses NetworkX. Reconstruction on promised input uses the Python standard library.
- `count_quotient(totals)` returns the decorated tree. Its nodes are indexed by rooted descendant taxon sets. An entry records rank, incoming run length, and the unordered partition of ports. `None` denotes the parent port. `counts_from_quotient` evaluates every total count from this representation.

## Verification

From this directory, run

```bash
lake build
lake env lean Audit.lean
uv run --no-project --with networkx==3.6.1 python verify.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The shortest-only suite exhausts all 209 labelled level-at-most-one networks on three through five taxa. The multiset suite checks 525 exhaustive and seeded instances against whole-graph simple-path enumeration, labelled graph isomorphisms and direct structural extraction of the count quotient. It also checks the singleton, binomial histograms through 64 serial diamonds, expanded streaming input, a 201-digit run length and a perturbed histogram with the correct extrema and path total. [Independent checks](verify.py)

## Formal scope

The package uses Lean and Mathlib 4.37.0-rc1 and local dependencies on [vaniersel2020.2-distinct-network-distances](../vaniersel2020.2-distinct-network-distances) and [huber2022.1-level-two-distance-reconstruction](../huber2022.1-level-two-distance-reconstruction). The local namespace is `MultisetReconstruction`.

| Declaration | Kernel-checked result |
| --- | --- |
| `bridgeEquiv`, `subdivisionEquiv` | Across a bridge the literal path type is the product of the two shore path types. Subdividing an actual edge preserves the path type between every pair of old vertices. |
| `primitive_count`, `literal_rank_metric`, `literal_same_visits` | All marked subdivisions of the triangle and the two theta templates have the prescribed path counts. For actual graph traversals assembled by bridges with arbitrary off-route graphs the two valuations give rank and same-side visit counts. |
| `rankMetric`, `zero_weight`, `recover_from_distances` | The weighted path identity, zero-edge criterion and executable rank/run decoder hold. A compact path is visible when every vertex is the meeting point with an observed taxon. |
| `recover_literal_row` | For a labelled graph with a compatible decomposition into marked block crossings and a visible, positively weighted root path, the row algorithm takes literal path cardinalities and returns every actual rank and run on that path. |
| `readSide_iff`, `read_literal_theta` | For any finite nonempty family of child branches satisfying the two valuation equations and with a child on a different side from the parent, the decoded relation agrees with side equality on all incident ports. The literal version derives the equations from child, exterior and cross-traversal certificates. |
| `inserted_extreme`, `histogram_bridge`, `serial_histogram` | Serial diamond insertion between actual graphs shifts the extremal distances. The simple-path generating polynomial multiplies across a bridge with one edge of shift. The literal two-leaf chain has polynomial z(2z³(1+z))ᵗ. |
| `low_exchange` | A shortest-only fitting row gives a marked graph isomorphism under shortest-distance injectivity for the two doubles and uniqueness of the connecting split. |

The paper proves the structural decomposition and visibility for arbitrary inputs in the source network class, the equivalence for the complete decorated tree, the algorithmic assembly, the encoding bounds and the runtime. The external level-one encoding theorem and cubic reduced-core reconstruction are cited explicitly.
