# Minimum decisive quartet coverage

[Read the paper](paper.pdf) · [LaTeX source](paper.tex)

Catalogue question fischer2025-perfect.2 asks for the minimum number of distinct taxon quadruples covered by a universally decisive collection of loci on $n$ taxa. A covered quadruple is counted once regardless of how many loci contain it. By Steel and Sanderson's four-way partition theorem this is exactly the minimum size of a tight four-uniform hypergraph.

| Taxa | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum | 1 | 4 | 9 | 14 | 25 | 36 | 53 | 75 | 99 | 130 |

At eight taxa, excluding 24 quartets requires only 13 six-vertex graphs and 291 reconstructed candidates. The 25-quartet example improves the 26 in Fischer and Pott's Example 3.23. At nine through thirteen taxa, explicit families attain the rounded vertex-link lower bound. The general exact minimum remains open. The paper reviews the earlier tight-hypergraph and co-hypergraph literature and claims no priority for individual small values.

If every prefix of an ordered taxon sampling design must already be decisive, its exact minimum is $1+\sum_{m=4}^{n-1}\lceil m(m-2)/3\rceil$. It costs asymptotically $4/3$ times the unrestricted minimum. The proof uses the published sharp triple theorem and the published asymptotic for unrestricted partition-crossing hypergraphs.

## Verification

From this directory, use the pinned Lean toolchain and Python 3.9 or later.

```sh
lake exe cache get
lake build
python verify.py
```

- [MinimumDecisive.lean](MinimumDecisive.lean) proves tightness and uniformity of vertex links, incidence double counting, and the graph, triple and rounded quartet lower bounds. It proves the exact necessary and sufficient condition for adding a taxon and the increment in the edge count.
- [FiniteCertificates.lean](FiniteCertificates.lean) proves the soundness of a finite branching certificate. Every surjective coloring has a rainbow four-subset. For each such anchor, a proof tree either exhibits an already rainbow observed quartet or branches on all four possible colors of another vertex.
- [SmallExamples.lean](SmallExamples.lean) gives the concrete four-uniform families at all ten orders, certifies their cardinalities and tightness, and specializes the general lower bound at the eight orders where it is sharp. The proof data can be regenerated with [make_certificates.py](make_certificates.py).
- [verify.py](verify.py) checks every four-partition independently. It also exhausts the six-taxon eight-edge families and all 291 candidates in the eight-taxon lower proof, using only the standard library. The manuscript supplies an additional elementary six-taxon lower proof.

The two exceptional lower exclusions at six and eight, the cited tree–partition equivalence, the all-orders triple upper construction and the unrestricted asymptotic are outside the Lean development.

Rebuild the PDF with two runs of `pdflatex -halt-on-error paper.tex`.
