# Describing every minimally resolved unrooted parent tree

For an unrooted profile, a parent on the union of its taxa displays each source if its restriction refines that source. A contraction-minimal parent loses display of at least one source under any proper internal-edge contraction. Both sources and parents may be multifurcating. For the question posed in option (3), the manuscript describes all contraction-minimal parents by small labelled internal trees and state graphs of leaf attachments. [Original, pp. 363–367](https://doi.org/10.1093/sysbio/49.2.363) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

If there are \(s\) distinct nontrivial partial input splits and the explicit input has length \(L\), preprocessing takes \(2^{O(s\log(s+1))}L^{O(1)}\) bit operations and space. The state graphs give the exact count and a rank for each parent. Rank access and listing have polynomial time per output after preprocessing, and a uniform integer rank samples a uniform parent. Incompatible inputs have count zero. A single quartet and a star on all \(n\) labels give \(2^{n-4}\) minimal parents.

Böcker gives a complete amalgamation description for a family with exponentially many binary parents and characterizes uniqueness in the excess-free binary case. Gentrius enumerates the binary stand of binary unrooted sources when it runs to exhaustion. Semple enumerates minor-minimal parents of rooted triples. The result here concerns contraction-minimal unrooted parents on arbitrary overlapping taxon sets. [Published parent families](../steel2000-supertrees.4-published-parent-families/README.md) · [Rooted enumeration](https://doi.org/10.1016/S0166-218X(02)00250-0)

## Reference implementation

Pass a JSON array of source trees on standard input. Taxon labels are strings and arrays group branches at internal vertices. The outer vertex of each tree has at least three branches, except for a tree on two leaves. Singleton labels are valid source trees. Each taxon appears at most once per source, and the union is nonempty.

```sh
printf '%s\n' '[["a","b",["c","d"]],["a","b","c","d","e"]]' | python -B checks/parents.py --list
python -B checks/verify.py
python -B checks/graph_oracle.py
```

The first output line gives the sorted taxon union and exact count. Each following tree is a list of its internal split sides oriented away from the first taxon. Pendant splits are implicit. Use `--rank i` for zero-based access, `--sample` for uniform sampling, or omit the flag for the count. The checks compare all returned ranks with laminar-system enumeration and independent enumeration by graph construction and contraction. They include the original two-parent example, incompatible input, multifurcating sources, and the single-split family with many unconstrained taxa.

## Lean scope

Lean proves the private-split criterion and edge bound, the exact single-split family and count, the equivalence between path-edge membership and extending an input split, sound decoding of admissible frames, and the count of accepting state traces. The inverse construction and uniqueness of the general labelled encoding, identification of the terminal state with the geometric hull condition, and the bit, delay and sampling bounds are manuscript results. [Lean scope](CLAIM_MAP.md) · [Standalone source package](palomar-source.zip)

The-Anh Vu-Le directed the research. OpenAI Codex developed the construction, proofs and reference implementation. Steel, Dress and Böcker posed the original problem.
