# Nodal and triplets metrics on tree-child time-consistent networks

Cardona, Llabrés, Rosselló and Valiente pose both parts of
**cardona2009-metrics1.1** in Part I, §1, p. 47 and §8, p. 60. Their Part II
defines the two extensions and proves that each is a metric, up to
leaf-label-preserving isomorphism, for networks on the same finite set of
taxa. Part II §2.2 uses Part I’s network class. Tree vertices have indegree
at most one and outdegree zero or at least two. Each hybrid vertex has exactly
one child, a tree vertex. Each internal vertex has a tree child. A temporal
assignment increases along arcs into tree vertices and is constant along
arcs into hybrid vertices. Both metric theorems allow nonbinary networks. [Part I](https://doi.org/10.1109/TCBB.2008.70) · [Part I, full text](https://www.researchgate.net/publication/23959750_Metrics_for_Phylogenetic_Networks_I_Generalizations_of_the_Robinson-Foulds_Metric) · [Part II, full text](https://www.researchgate.net/publication/26706814_Metrics_for_Phylogenetic_Networks_II_Nodal_and_Triplets_Metrics)

**Nodal distance.** For leaves $i,j$, let $[i,j]$ be the lowest among common
ancestors that lie on every root-to-leaf path for at least one of the
two leaves. Set $\ell_N(i,j)$ to the shortest directed path length from
$[i,j]$ to $i$. Thus the two directed lengths for each unordered pair
are separate entries. Section 4 uses the Manhattan distance between these
matrices. Theorem 1, p. 458, proves that equal matrices imply a
leaf-label-preserving isomorphism and conversely. Corollary 2, p. 459,
gives the metric. On trees, $[i,j]$ is the usual least common ancestor
and the two entries give the split nodal distance on rooted trees.
[Part II, §4](https://doi.org/10.1109/TCBB.2008.127)

**Triplets distance.** For each unordered triple $\{i,j,k\}$, retain the
pair-labelled least common semistrict ancestors $[i,j]$, $[i,k]$ and
$[j,k]$, with coincidences and their reachability order. The paper
represents that order by a transitive reduction. Section 5 compares
the sets of these diagrams by the size of their symmetric difference.
Theorem 3 and Corollary 3, p. 461, prove separation and the metric
property. On trees, each diagram records the resolved pair or the
unresolved three-leaf star. With the paper’s normalization, each
disagreeing three-leaf set contributes two to the distance.
[Part II, §5](https://doi.org/10.1109/TCBB.2008.127)

Both metrics are studied beyond separation. Section 6, p. 462, gives
algorithms bounded by $O(n^4)$ and $O(n^5)$ time respectively, where $n$
is the number of leaves. Sections 4–5 study extremal distances. That
includes the triplets diameter $2\binom{n}{3}$ in Proposition 6 and
the positive minimum of two for $n\ge3$ in Theorem 4. These results
fulfill Part I’s request to define and study both extensions.
[Part II](https://doi.org/10.1109/TCBB.2008.127)

The source was screened against repository packages and open and closed
pull requests by ID and metric terminology. The related path-length
preprint covers the nodal component. The later rooted-triplet distance
of Jansson et al. uses tree triplets consistent with a network, a
different construction from Part II’s semistrict-ancestor diagrams.
[Path-length preprint](https://arxiv.org/abs/0807.0087) · [Jansson et al., 2021](https://doi.org/10.1007/s00453-021-00802-1)
