# Direct hardwired Robinson–Foulds distance by forest leaf groups

Let $M,E$ count vertices and arcs across the inputs. Cut all arcs entering vertices with multiple parents. Let $g$ count components containing labelled sinks across both forests, including an extra group on each side with missing labels. On an address-sized word RAM with $w=\Theta(\log(M+E+2))$ and word-sized labels, exact multiset RF takes deterministic $O((M+E)(1+g/w))$ time and $O(M+E)$ words without building the cluster collections. A reduction from Orthogonal Vectors gives a conditional obstruction to a truly subquadratic general algorithm.

The bound is linear for $g=O(w)$, even with unbounded reticulation indegree. It improves the general packed bound when $g=o(n)$ for $n$ distinct labels. With common labels it also gives the same time for unweighted tripartitions by pairing reachable keys with dominator subtree moments. A strict speedup on every unrestricted input regime remains open.

[Paper](../../../answers/packages/asano2012.1-direct-reticulation/docs/paper.pdf) · [Proof map](../../../answers/packages/asano2012.1-direct-reticulation/docs/FORMALIZATION.md)

The [spanning-tree construction](../../../answers/packages/asano2012.2-deterministic-runs/direct.md) gives a direct algorithm for bounded total reticulation. The [forest implementation](../../../answers/packages/asano2012.1-direct-reticulation/solve.py) uses the groups with marked sinks.
