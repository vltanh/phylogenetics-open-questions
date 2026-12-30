# Source and model

## The problem

[To and Habib, CPM 2009](https://doi.org/10.1007/978-3-642-02441-2_25), §1, p. 276, ask about minimizing level among consistent networks on extremely dense inputs. The [author manuscript](https://arxiv.org/abs/0901.1657) and §2 give the binary directed graph, triplet subdivisions and undirected block convention. [Question to2009.2](../../../../questions/to2009.2.json) uses this meaning. In §4, p. 287, treerank is the least level of a network representing the given triplets. The [treerank conjecture](../../../../questions/to2009.3.json) asks for hardness on dense or extremely dense instances.

An admissible input is a table $T$ known to equal the complete display profile $R(N_0)$ for some network $N_0$. A feasible output $N$ need only satisfy $T\subseteq R(N)$. The reduction provides an explicit $N_0$ even for no instances. The decision question tests the existence of a containing $N$ with level at most the supplied cap. Recognition of reflectivity for arbitrary tables is a separate question.

The manuscript and [Lean definitions](../lean/ReflectiveLevel/Defs.lean) allow blocks with one or two exits. Level counts reticulations in nontrivial biconnected blocks. The binary singleton convention supports restriction to one leaf. A finite rooted network has a sink, so an empty taxon set admits no such witness. The exact factorization includes this nonemptiness condition. [Factor.lean](../lean/ReflectiveLevel/Factor.lean) gives the empty counterexample explicitly.

## Literature and dependencies

| Source | Scope |
| --- | --- |
| [To and Habib (2009)](https://doi.org/10.1007/978-3-642-02441-2_25) and [Habib and To (2012)](https://doi.org/10.1142/S0219720012500138) | The polynomial algorithms for dense input at a fixed level permit the exponent to depend on that cap. |
| [van Iersel and Kelk, Algorithmica (2011)](https://doi.org/10.1007/s00453-009-9333-0) | Section 5, Observation 3, Lemma 4 and Theorem 4 concern exact reflection, maximal SN-sets and the fixed-cap algorithm. The quotient proof here uses common clades in switching trees and works with the exit convention of To and Habib. |
| [van Iersel and Kelk, When two trees go to war (2011)](https://arxiv.org/abs/1004.5332) | Theorems 1–3 and Corollary 4 transfer hardness to the dense union of two trees' triplets. That argument gives no guarantee that the union itself is a full network profile. |
| [van Iersel, Kelk and Mnich, Proposition 2](https://arxiv.org/abs/0712.2932) | The universal two-branch construction gives the $q-1$ bound used for finite search. |
| [van Iersel and Linz, chain reduction](https://arxiv.org/abs/1203.4067) | The multiple-tree kernel uses common chains and sides of a generator. Here matching masks on outside pairs and a monotone score on probes allow shortening from individual triplets. |
| [Alimonti and Kann (2000)](https://doi.org/10.1016/S0304-3975(98)00158-3) | Theorem 3.1 and the regularization on page 129 give APX-completeness of minimum Vertex Cover on simple cubic graphs. |
| [Impagliazzo, Paturi and Zane (2001)](https://doi.org/10.1006/jcss.2001.1774) | The sparsification lemma in §2 transfers the exponential time hypothesis to formulas with linearly many clauses. |
| [Karp, Reducibility among combinatorial problems (1972)](https://doi.org/10.1007/978-1-4684-2001-2_9) | The NP-completeness of Node Cover, also called Vertex Cover, supplies the source problem. An undirected edge can be indexed with its endpoints in either order. An isolated vertex may be adjoined to ensure a nonempty vertex set. |

The [proof map](FORMALIZATION.md) separates the finite reduction and algorithmic correctness statements proved in Lean from the complexity-theoretic background and the polynomial-time accounting.
