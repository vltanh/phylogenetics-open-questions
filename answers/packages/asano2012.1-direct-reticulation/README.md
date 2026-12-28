# Direct hardwired Robinson–Foulds distance by forest leaf groups

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

Let $M,E$ count vertices and arcs across the inputs. Cut all arcs entering vertices with multiple parents. Let $g$ count components containing labelled sinks across both forests, including an extra group on each side with missing labels. On an address-sized word RAM with $w=\Theta(\log(M+E+2))$ and word-sized labels, exact multiset RF takes deterministic $O((M+E)(1+g/w))$ time and $O(M+E)$ words without building the cluster collections. A reduction from Orthogonal Vectors gives a conditional obstruction to a truly subquadratic general algorithm.

The bound is linear for $g=O(w)$, even with unbounded reticulation indegree. It improves the general packed bound when $g=o(n)$ for $n$ distinct labels. With common labels it also gives the same time for unweighted tripartitions by pairing reachable keys with dominator subtree moments. A strict speedup on every unrestricted input regime remains open.

[The RF implementation](solve.py) reads a JSON array of graphs. Each graph gives `children` as adjacency lists pointing to larger zero-based indices, plus `labels` with a distinct integer or string at each sink and `null` elsewhere. The order starts at the root. The [tripartition implementation](trip.py) uses the same inputs and accepts `allow_root=True` for the vertex-matching convention. The Python code uses dictionaries for class names and binary lifting for dominator construction. The deterministic time analysis uses radix sorting and linear dominator construction.

Lean checks reachability within the cut forest, scan certificates under the parent and scan-order conditions, split detection, interval moments, key comparison, total overlap, strict-set pairing, charge preservation and the paths in the Orthogonal Vectors gadget. The paper constructs the certificates, interprets the dominator trees and derives the graph sizes and time bounds.
