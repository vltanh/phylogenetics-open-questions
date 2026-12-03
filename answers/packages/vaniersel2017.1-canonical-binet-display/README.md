# Canonical level-one displays of binets

**Claimed for `vaniersel2017.1`.** A binary level-one display preserving a specified group of input symmetries exists exactly when the group order is a power of two. For three taxa with tree binets on every pair, any choice of a binary display breaks symmetry. Allowing ordinary multifurcations gives a polynomial-time level-one display that commutes with every taxon renaming on every compatible input. The smallest orbit of binary displays has size equal to the odd part of the order of the input automorphism group. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

The source asks its question in Section 8 and defines level for binary graphs in Section 2.2. Its Theorems 2 and 3 establish the typed-split construction and ordinary compatibility. Huber et al., Section 3 and Theorem 1, give an earlier polynomial algorithm with arbitrary choices. Here canonicity means commutation with relabellings up to a leaf-labelled isomorphism. Our negative result and subgroup characterization concern the source's binary class. The positive multifurcating variant extends the same block condition. PR 211 concerns counting networks for a dense, complete profile. [Original question and hypotheses](https://doi.org/10.1007/s11538-017-0275-4) · [Prior algorithm](https://doi.org/10.1007/s00453-015-0069-8) · [Adjacent counting PR](https://github.com/vltanh/phylogenetics-open-questions/pull/211)

## Implementation

`canonical(taxa, observations)` in [canonical.py](canonical.py) returns a network expression or `None` for incompatible input. An observation is `('T', x, y)` or `('R', x, y)`, with the second label below the reticulation in the latter. `digraph(expression)` expands the result into its root, adjacency dictionary and leaf map. The general subgroup criterion is an existence theorem. The implementation computes the canonical multifurcating display.

```sh
python -B checks/verify.py
python -B checks/package.py --check
```

The first command compared all 4096 thin inputs on four labels with 405 binary fork/triangle expressions. For the 2480 compatible inputs, the checks computed restrictions from the DAG by lowest stable ancestors, verified all predicted minimum orbit sizes and transported each constructed display by all 24 permutations. The second command checked the three Challenge targets and Solution wrappers. Tectonic compiled the TeX manuscript and the metadata passed JSON-schema validation.

## Lean and Palomar

The [Lake project](lean) is self-contained, with pinned dependencies, a [Challenge](lean/palomar/CanonicalBinet/Challenge.lean), [Solution](lean/palomar/CanonicalBinet/Solution.lean), comparator configuration and metadata. All three main proofs in [Results.lean](lean/CanonicalBinet/Results.lean) remain explicit `sorry` obligations. Compilation, the kernel axiom audit, Comparator and Palomar preflight were deferred. The closures of those obligations are the remaining formal work.

| Paper | Lean target | Source bridge |
| --- | --- | --- |
| Theorem 1 | `canonical_display` | A selector on thin observations is equivariant for every permutation of the numbered taxa. Its output is a recoverable valid directed graph satisfying the block criterion and displaying each input observation. The executable and paper give the explicit algorithm and running time. |
| Theorem 3 | `binary_symmetries` | A subgroup acts on leaf labels. Each of its permutations must lift to a vertex isomorphism of the same binary graph. |
| Corollary 4 | `least_orbit` | The graph's orbit size is the input symmetry group order divided by the order of the subgroup lifting to the graph. An odd value dividing every orbit size is attained. |

[Graph definitions](lean/CanonicalBinet/Defs.lean) use labelled sinks, source recovery, reachability under deletion to express stable ancestors, the induced path subgraph, unary suppression with edge coalescence, and the three explicit pair shapes. The degree test for ordinary vertices allows multifurcations in the enlarged class. Theorems 3 and 4 explicitly require binary outputs. The formal source represents universal existence in Theorem 1. It does not implement the graph algorithm inside Lean.

The-Anh Vu-Le directed the catalogue research. OpenAI Codex wrote the new mathematics, manuscript, software and draft formalization. The mathematical claim is awaiting independent review.

The Palomar registry metadata parser accepted the original-proof provenance, project description and remaining metadata fields.
