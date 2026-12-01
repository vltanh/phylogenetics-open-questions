# Three-blob identifiability under displayed trees

**Verification, 29 November 2026.** The pinned Lean build, axiom audit and sandboxed Comparator passed. The draft notes below record the original review.

This package addresses **`allman2025.1`**, the A-3blob question in [Allman, Ané, Baños and Rhodes (2025), §5.6](https://doi.org/10.1007/s11538-025-01545-8). The result depends on which gene-tree information is retained.

- **Quartet CFs: negative answer.** A literal binary network with six sampled leaves and an internal triangle has exactly the same complete rooted topological displayed-tree law as its contracted tree, for every interior inheritance probability and all positive edge lengths. Arbitrary pendant graftings and finite exterior mixtures preserve equality. Thus no replacement CF invariant can universally detect the triangle, even with more sampled copies.
- **Metric gene trees: positive generic result.** Recover three tripod arms from pairwise distances. For a triangle, the two non-hybrid arms have covariance `−γ(1−γ)t² < 0`. Independent pendant two-blob decorations preserve this signal. Every finite DT arm covariance is a polynomial in lengths and inheritance probabilities. The published three-sunlet subnetwork lemma supplies a nonzero specialization for any binary nontrivial three-blob, proving generic detection of arbitrary-level three-blobs by a nonzero off-diagonal arm covariance. Trivial central three-blobs with independent pendant two-blob extensions have zero off-diagonal covariances.
- **Broader reconstruction consequence.** Combined with the published Lemma 4.2 and Theorem 4.5, the metric result extends generic DT identifiability from binary **C5 to C4** networks in the source's precise class definition. The full metric gene-tree law with one sample per taxon identifies the semidirected topology and the internal tree-edge lengths **inside blobs**, in substitutions per site. This corollary is proved in the paper using cited reconstruction theorems; it is not an additional Lean target.

The negative result answers the catalogue's **CF-only** question. The positive result uses **metric** data and the fixed-edge-length, independent-switching DT model. It does not give internal topology recovery for arbitrary networks, cut-edge or hybrid-edge lengths, a finite-sample testing calibration, or a gene-tree-error guarantee. Shared locus-wide rate variation or correlated arm errors require a separate model.

## Paper and formal scope

The [paper](docs/paper.pdf) and its [LaTeX source](docs/paper.tex) contain the graph, distribution and covariance proofs, prior work, and a theorem-to-Lean map. [Defs.lean](lean/ThreeBlob/Defs.lean) defines literal edges, raw displayed trees, suppression, grafting, finite laws, port cuts, and covariance polynomials. [Main.lean](lean/ThreeBlob/Main.lean) provides the proof scripts.

| Part | Coverage |
| --- | --- |
| Concrete obstruction | The 13-vertex DAG has six sampled leaves, one internal triangle and exactly two parental switchings. Lean checks degrees, a topological order, three boundary-cut certificates, the actual switching edge sets and both suppressed trees. |
| Distribution | Equality of the entire rooted law, arbitrary leaf graftings, finite exterior mixtures, and impossibility of a detector. The root of the explicit family is outside the triangle. |
| General topological contraction | Finite three-port split absorption is formalized. The arbitrary-graph pruning argument is written in the paper and applies to **unrooted** topological laws; generic raw graph operations are not claimed formalized. |
| Metric signal | Arm recovery; the exact covariance, sign and degeneracies; arbitrary correlated-noise sensitivity; independence proved through product-weight finite sums. |
| Arbitrary-level metric detection | Explicit switching covariance polynomials and a nonzero-specialization certificate are formalized. The network-to-three-sunlet step uses the published **Lemma 2.3**, and the graph-to-path-incidence construction is a paper argument. Generic means outside a proper common zero algebraic set. |
| C4 reconstruction consequence | Paper-only Corollary 12 combines metric A-3blob with published A-ToB, A-4circ, A-4len, hybrid-descendant identification and reconstruction theorems. No formalization of those published reductions is claimed. |

In the concrete diagram, block **A** is below the hybrid. In the metric formulas the two non-hybrid arms are relabelled **A,B**; they correspond to concrete blocks **B,C**. Both the manuscript and exact graph checks make this distinction.

## Validation status

**Reviewed draft; no Lean compilation was run, as requested.** No Lean kernel, Comparator or NanoDa acceptance is claimed. The package has 17 independently stated Palomar targets. Static checks confirm identical copied definitions, identical Challenge/Solution headers, and no proof holes outside the intentional Challenge placeholders.

Independent exact-rational checks passed:

- Both literal edge-deletion switchings reduce to the same rooted tree.
- All 15 six-sample quartet restrictions agree with the contracted tree.
- All six proper three-port cuts are absorbed.
- 36 metric cases use distances computed by traversal of the actual switching graphs.
- 36 product-noise cases preserve the negative covariance.

```sh
python3 checks/verify.py
python3 checks/check_package.py
```

## Palomar package

The [Challenge](lean/palomar/ThreeBlob/Challenge.lean) imports only Mathlib and contains an independent copy of the definitions. The [Solution](lean/palomar/ThreeBlob/Solution.lean) repeats its statements and proves them from the library. The [comparator configuration](lean/palomar/ThreeBlob/comparator.json), [metadata](lean/palomar/ThreeBlob/formalization.yaml), pinned Lake manifest and axiom-audit source are included.

Project path: `allman2025.1-displayed-three-blob-obstruction/lean`.

The package is laid out for submission; the following verification remains for a subsequent compiled run:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ThreeBlob/comparator.json
```

No Palomar submission or registration has been made. Compilation and comparator checks may reveal draft elaboration issues and should precede any claim of machine verification.

## Research decisions

[RESEARCH.md](RESEARCH.md) records two older candidate routes stopped as prior art, including corrections to the catalogue's account of metric edge identifiability and DT/common-inheritance tree-of-blobs identifiability.

The-Anh Vu-Le directed this work. OpenAI Codex drafted the arguments, Lean scripts, manuscript and checks. Independent human mathematical review and publication-priority assessment remain outstanding. Apache-2.0; see the repository [LICENSE](../../docs/LICENSE).
