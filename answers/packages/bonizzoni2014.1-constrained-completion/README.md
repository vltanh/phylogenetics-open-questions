# Constrained persistent perfect phylogeny with few loss choices

This draft answers part of [bonizzoni2014.1](../../../questions/bonizzoni2014.1.json). Each character can be gained once and lost once below its gain. An eligible zero may have either no gain or both events on the observed path. A forbidden zero may have no gain.

- Delete every column whose positive support is nested with or disjoint from every other positive support. A cluster transformation restores all deleted columns as irreversible characters and preserves forbidden zeros.
- If the remaining instance has $k$ columns with both a positive and an eligible zero, enumerate at most $(2k+1)^{2k}$ event parent maps and solve a Horn-SAT problem for each. The polynomial work depends on the full input size.
- If every retained column has at most one eligible zero, solve the instance with $O(nm^2)$ work on a nonempty $n$-by-$m$ matrix using 2-SAT. The class includes arbitrary complete conflict graphs. If $b$ eligible zero cells occur in retained columns with at least two such cells and a positive, enumerate those $b$ binary choices before applying 2-SAT.

The [manuscript PDF](docs/paper.pdf) gives the proofs, the exact running times including empty inputs, a separation from edgeless conflict graphs, and the equivalence with the arbitrary-output-tree GCC problem on the allowed sets $\{0\},\{1\},\{0,2\}$. The [TeX source](docs/paper.tex) accompanies it. The general complexity for unrestricted constrained matrices remains open in this investigation.

## Source comparison

| Primary source | Match to this question |
| --- | --- |
| [Bonizzoni, Carrieri, Della Vedova and Trucco (2014)](https://doi.org/10.1186/1471-2164-15-S6-S10) | Definition 1 and pp. 4–5 give the all-zero root, event order, forbidden cells and the exact GCC encoding. Theorem 6 and the subsequent search-tree algorithm cover edgeless conflict graphs and the total-character parameter. The Conclusions ask for the general complexity. |
| [Della Vedova, Patterson, Rizzi and Soto (2017)](https://doi.org/10.1007/978-3-319-58741-7_1) and [Maňuch, Patterson and Gupta (2011)](https://doi.org/10.1007/978-3-642-21260-4_41) | The 2017 Table 1 separates GCC case 6 by output topology. Paths are NP-complete by the 2011 work, and the arbitrary-tree version is listed open. A constrained instance with three fully specified singleton positive supports can require a three-branch tree, so the path hardness does not transfer by retaining the same matrix. |
| [Gusfield (2015)](https://arxiv.org/abs/1506.00678) | Theorem 3.1 and §3.1 give an unconstrained extended-matrix equivalence and the equalities for twin entries. Section 4.1 notes safe deletion of unconflicted columns in the unconstrained problem. The proof here preserves arbitrary forbidden cells under reinsertion. |
| [Bonizzoni, Della Vedova and Trucco (2016)](https://arxiv.org/abs/1611.01017) | Theorem 33 of this preprint claims a polynomial algorithm for ordinary red–black graphs without the CPPP forbidden-cell input. Its result does not establish the general constrained case. |
| [Bonizzoni, Della Vedova, Soto Gomez and Trucco (2025)](https://doi.org/10.1007/s11047-025-10039-4) and [open text](https://arxiv.org/abs/2507.18281) | Sections 5–6 give polynomial recognition for maximal red–black graphs, where no positive support properly contains another. The input carries no CPPP forbidden-cell constraints. |
| [Feng and El-Kebir (2025)](https://doi.org/10.4230/LIPIcs.WABI.2025.9) | Theorem 27 characterizes unrestricted unconstrained 1-Dollo feasibility recursively. Section 5 reports an exponential worst-case algorithm by that route. |
| [Sashittal et al. (2023)](https://doi.org/10.1186/s13059-023-03106-5) | Theorem 3 concerns a read-count objective with copy-number clustering and is NP-hard even at zero losses. Its hypotheses differ from exact CPPP with forbidden cells. |

The local catalogue and package search returned the source row only. GitHub all-state PR searches for the exact ID, the paper ID, and the name of the constrained problem found no earlier contribution under those terms. Dated primary-literature queries for constrained complexity, the GCC state sets and SAT or laminar completion yielded the scoped results above.

## Checks and standalone source

From this directory, run `python3 checks/verify.py`. The check compares against a separate brute-force completion oracle, then tests reconstructed signed event trees directly against the observations and forbidden cells. It covers 864 exhaustive comparisons with up to three taxa and two arbitrary columns, 8,540 exhaustive comparisons with three sparse columns, 240 seeded mixed or sparse comparisons, and 15 complete-conflict instances.

The `lean/` project and [standalone Palomar archive](submission/palomar-source.tar.gz) contain pinned dependencies, shared definitions, eight draft targets, and matching Challenge and Solution declarations. All eight library proofs are unfinished. Lean elaboration, kernel checks and Comparator were deferred. The runtime bounds are analyzed in the manuscript. The Lean draft states the reduction equivalences and search-space cardinalities.

The-Anh Vu-Le directed the research. OpenAI Codex developed the arguments, TeX manuscript, checks and draft Lean statements. Paola Bonizzoni, Anna Paola Carrieri, Gianluca Della Vedova and Gabriella Trucco posed the original question. The paper and comparator metadata give the full attribution.
