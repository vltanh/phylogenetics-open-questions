# Proof and verification scope

Van Iersel, Moulton and Murakami ask about reconstructibility at level bounds at least three. Their graph class permits a bridge with a leaf-empty side. The published collisions establish nonuniqueness for some data, and Huber and colleagues give a sufficient shortest-distance criterion in a class where each cut edge induces a unique split. [Original question and Lemma 3.2](https://doi.org/10.1016/j.aam.2020.102075) · [Huber and colleagues, Section 2.1 and Theorem 1](https://doi.org/10.1016/j.dam.2021.09.026)

| Lean declaration | Scope |
|---|---|
| `path_core_order` | A labelled cover by interior vertices of injective paths has order at most the taxon count plus the sum of their lengths minus one per path. |
| `saturated_subgraph_eq` | A nonempty vertex set with equal ambient and internal degree at each vertex must fill a connected ambient graph when its internal adjacency stays in that set. |
| `pendant_path_avoids` | A simple path whose endpoints are in the core stays in it if every edge leaving the core uses the same core socket. |
| `completion_order_bound` | Attaching rank-three caps and allowing one diamond gives the claimed polynomial witness order bound. |

The manuscript constructs simple cubic caps and serial diamonds, proves the finite or infinite classification, and proves polynomial verification for an explicit shortest observation or an expanded multiset observation. The tests compare exact path lengths and degrees in cap families, exercise capped and exact-level observations, and include repeated path lengths. The classifier deduplicates saturated candidates by exhaustive label-preserving graph comparison.
