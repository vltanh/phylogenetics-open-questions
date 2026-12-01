# Source and formalization audit

Gramm defines the strict order-preserving submatrix problem on real entries in §3.2 and asks for suitable exact parameters in §10.1.1, p. 169. His earlier negative result parameterizes by the dimensions retained. Ben-Dor, Chor, Karp and Yakhini §3 give an NP-hardness construction for that formulation. The first author’s benchmark discussion and Gramm’s request refer to permutable columns. [Gramm](https://d-nb.info/973911271/34) · [Ben-Dor et al.](https://doi.org/10.1089/10665270360688075)

Humrich, Gärtner and Garriga, §§III.C–D, program (5), fix a column threshold and maximize row support after selecting an anchor. Running the published subproblem with a specified threshold answers dimension feasibility. Its parameter is the number of input columns. A direct ordered-column-subset test in our paper makes the tie convention explicit. The weighted area objective in Hochbaum and Levin’s prescribed-order problem is distinct. Trapp and Prokopyev's Propositions 1–2 give exact algorithms parameterized by either total input dimension. The companion submission supplies the same anchor search and the same two graph constructions. The distinct contribution of this supplement is its budget-preserving reduction to an induced submatrix of polynomial size. [Companion submission](https://github.com/vltanh/phylogenetics-open-questions/pull/711) · [Trapp and Prokopyev](https://doi.org/10.1287/ijoc.1090.0358). [Published parameterized algorithm](https://doi.org/10.1109/ICDM.2011.10) · [Approximation variant](https://hochbaum.ieor.berkeley.edu/html/pub/Order-PreservingTransAlgorithms2013.pdf)

The new search bounds the anchor choices and returns a witness. The small matrix kernel lifts the Fafianie–Kratsch rank-four hitting-set reduction back to the original matrix with two separate deletion budgets. We credit the counter rule to those authors. The two exact graph-gadget optima imply W[1]-hardness in either separate deletion budget. [Fafianie and Kratsch, Algorithm 4](https://arxiv.org/abs/1504.08235)

| Manuscript result | Lean target |
|---|---|
| Strict order iff no tie or opposing order remains | `OrderBudget.obstruction` |
| Exact anchor search with separate budgets | `OrderBudget.anchor_search` |
| Bounded kernel retaining original rows and columns, extension of deletion sets | `OrderBudget.matrix_kernel` |
| Maximum retained columns for the row-budget gadget | `OrderBudget.row_optimum` |
| Maximum retained rows for the column-budget gadget | `OrderBudget.column_optimum` |

`Table` uses natural numbers. Sorting the values in each original row and assigning equal values the same rank preserves every comparison used in the problem. `Quota` quantifies over retained rows and columns and a strict common column order. The two gadgets use a simple graph with unique edge indices and concrete block entries. The source supplies mathematical proofs of all five declarations. Their Lean implementations each contain one `sorry`, and Challenge contains five further deliberate placeholders. Rank compression, the full polynomial-time kernel construction, FPT running time, and the reduction from parameterized Clique are paper arguments. Human review is pending.

An independent Codex agent read the proof, including both parameter maps and the saturation count for the kernel. Against independent enumeration, Python checked 4,698 matrix decisions and their kernels and 228 exact graph-gadget optima. Tectonic produced the PDF. The static Palomar metadata and source checks compare statement signatures and inspect module declarations. Lean compilation, the kernel axiom audit, Comparator and registry verification were deferred.
