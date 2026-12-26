# gramm2003-consensus.30

Gramm’s thesis, §10.1.1, pp. 168–169, asks for further weighted Cluster Editing reductions and faster fixed-parameter algorithms for analogous forbidden-subgraph editing problems. It names Directed Perfect Phylogeny as an example. The proposed joint parameter consisting of the edit budget and cluster count is the preceding question, `gramm2003-consensus.29`. [Thesis](https://d-nb.info/973911271/34) · [Adjacent catalogue question](../../../questions/gramm2003-consensus.29.json)

## Weighted Cluster Editing

Böcker, Briesemeister and Klau (2011), §2, assign a signed weight $s(uv)$ to each unordered pair of distinct vertices. A positive sign gives an edge with deletion penalty $s(uv)$. A nonpositive sign gives a nonedge with insertion penalty $-s(uv)$. The objective is the total penalty for transforming the graph into a disjoint union of cliques. The number of cliques is free. This is the weighted objective on thesis p. 168. Their polynomial-time tests include the following. [Journal article](https://doi.org/10.1007/s00453-009-9339-7) · [Full text at CWI](https://ir.cwi.nl/pub/14843/14843A.pdf)

- Rule 1 and Lemma 1 can forbid inserting a nonedge $uv$ if $-s(uv)$ is at least the sum of positive edge weights incident to $u$. Moving $u$ to a singleton in a solution that inserts $uv$ avoids paying for that insertion and costs at most the indicated sum. Rules 2 and 3 and Lemma 1 identify heavy edges whose endpoints may be contracted. Rule 3 compares the edge weight with the sum of the remaining positive weights at both ends.
- Rule 4 and Lemma 2 can contract an entire candidate set $C$ when the minimum cut weight on the positive edges inside $C$ is at least the sum of the cost of completing $C$ to a clique and the cost of cutting positive edges from $C$ to the outside. A solution splitting $C$ already pays at least that cut weight. The paper uses greedy candidate selection to decide which sets to test.
- Section 4, equations (8)–(9), bounds the cost of imposing either status on a pair. A bound above a feasible clustering's cost safely rules out that status in an optimum. A greedily computed clustering can supply the feasible upper bound.

Section 7, Table 1, reports average vertex reduction ratios from 0.35 to 0.89 across size groups of weighted protein-similarity instances. The reported reductions are empirical. The earlier weighted search trees of Böcker, Briesemeister, Bui and Truß (2009) assume positive integral edit costs for their running time in the total-cost budget. The signed-weight preprocessing applies to the broader model in the 2011 paper. [Weighted search-tree paper](https://doi.org/10.1016/j.tcs.2009.05.006)

## Forbidden-subgraph editing

Gramm cites Pe’er, Shamir and Sharan’s 2002 paper to identify the phylogeny example. The journal version by Pe’er, Pupko, Shamir and Sharan (2004), §3.1, Theorem 3 and Fig. 4, identifies the obstruction in a **complete** binary matrix. Translated to its incidence graph, an entry equal to 1 is an edge from its taxon to its character. A directed perfect phylogeny exists exactly when the graph avoids an induced $P_5$ with both endpoints on the taxon side. The corresponding two columns contain the three rows $(1,0)$, $(1,1)$ and $(0,1)$. These witnesses are precisely a nonempty intersection and both nonempty differences between two column supports. Flipping an entry toggles precisely one cross-part pair, and the number of entries changed is the number of toggles. This gives an equivalence in both directions for every complete binary matrix and every integer budget $k\ge 0$. [SWAT paper](https://doi.org/10.1007/3-540-45471-3_37) · [Journal version, Theorem 3](https://www.tau.ac.il/~talp/publications/siamJ2004.pdf#page=6)

Tsur (2023), Abstract, gives an $O^*(3.24^k)$ algorithm for exactly this bipartite editing problem. Here $O^*$ omits polynomial factors in the input size. Either flip direction costs one. The same paper gives $O^*(2.22^k)$ for a second forbidden pattern, induced $P_4$, in bipartite Bicluster Editing. Komusiewicz and Uhlmann (2014), Theorems 1–2 and Corollary 1, give a cubic-vertex kernel and an additive $O(3.68^k+|V_c|^2|V_t||E|)$ bound for Flip Consensus Tree. [Tsur](https://doi.org/10.1016/j.tcs.2023.113796) · [Komusiewicz and Uhlmann](https://doi.org/10.1007/s00453-012-9663-1) · [Author copy](https://www.uni-marburg.de/de/fb12/arbeitsgruppen/algorith/paper/flip-tree-algorithmica.pdf/@@download/file/flip-tree-algorithmica.pdf)

| Input and allowed changes | Result |
| --- | --- |
| A complete binary matrix, with known entries allowed to flip | The Tsur and Komusiewicz–Uhlmann results apply. |
| An incomplete matrix, with only question marks assigned to bits | This is the graph-sandwich problem in Pe’er et al., Proposition 7. Bernardini, Bonizzoni and Gawrychowski (2021) give input-linear $O(nm)$ time. |
| An incomplete matrix, with question marks free and known entries allowed to flip | This is Minimum-Flip Supertree. Böcker et al. (2011, preprint), Theorem 1, prove W[2]-hardness in the budget for the decision form on input matrices. |

[Graph-sandwich formulation](https://www.tau.ac.il/~talp/publications/siamJ2004.pdf) · [Linear-time completion](https://doi.org/10.1007/978-3-030-83508-8_13) · [Minimum-Flip Supertree hardness](https://arxiv.org/abs/1112.4536)
