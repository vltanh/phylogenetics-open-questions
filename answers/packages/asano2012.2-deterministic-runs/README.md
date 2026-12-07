# Deterministic linear-time hardwired cluster comparison at fixed level

The network Robinson–Foulds distance is half the multiset symmetric difference of the hardwired clusters. Each vertex contributes one occurrence of its reachable leaf set, including each leaf's own label. Labels are distinct within a network, and the alphabets of the two networks can differ.

For each fixed level, the exact distance can be computed in deterministic linear time and space in the input graph size on an address-sized word RAM with multiplication and bit operations. The two networks can use independent native leaf orders. The theorem also applies to supplied interval lists having fixed spread, the maximum number of intervals in a cluster row.

Asano and colleagues' journal article proves a native spread bound of \(k+1\) at level \(k\), and its Theorem 6 compares two orders when one has spread one. This covers a tree or a level-one network paired with a level-\(k\) network. Section 7 asks for an efficient algorithm when both may have level above one. The conference version sorts local interval lists without reconciling their numberings. With respective DFS orders \(a,b,c\) and \(a,c,b\), the trees `((a,b),c)` and `((a,c),b)` have the same local interval rows, although their RF distance is one. [Journal, Lemma 6, Theorem 6 and Section 7](https://doi.org/10.1016/j.ins.2012.01.038) · [Conference, Algorithm 3 and Theorem 1](https://doi.org/10.1007/978-3-642-13509-5_18)

## Native graph preprocessing

Fix a directed spanning tree \(T\) by choosing one parent per nonroot vertex. Number the original leaves in depth-first order in \(T\). The original leaves of every subtree of \(T\) form one interval, possibly empty. Decompose the underlying undirected graph into edge blocks, including bridges, and root the block–vertex incidence tree at the network root. For each nonroot vertex \(v\), call its closest block to the network root its parent block.

Each block meets the portion of the graph toward the root at one entrance vertex. Every directed root-to-vertex path in the block must pass through that entrance. Thus a directed path starting at a nonroot vertex \(v\) cannot leave its parent block toward the root. It would have to reach the entrance and create a directed cycle. Once a path leaves the parent block through another vertex \(x\), it enters a descendant portion attached at \(x\). It cannot return to the parent block on a simple path. Every root-to-vertex path in that descendant portion passes through \(x\), so its vertices lie below \(x\) in \(T\).

Consider a path from \(v\) to a leaf, restricted to its initial portion in the parent block. If that portion only uses arcs of \(T\), the leaf lies in the subtree of \(v\). Otherwise let \(h\) be the head of the last omitted arc on that portion. The remaining portion in the block uses only arcs of \(T\), so the leaf lies in the subtree of \(h\). Conversely, any leaf in the subtree of \(v\) or in the subtree of a reachable omitted-arc head in the parent block is reachable from \(v\). The union of their subtree intervals is therefore exactly the cluster of \(v\). The root has the interval of all labels.

The low-link edge-stack algorithm constructs the blocks in linear time. Within each block, attach a bit to each distinct omitted-arc head. Process arcs in reverse topological order, using a mask per vertex–block incidence to compute which heads that vertex reaches inside the block. Each occurrence is a member of a block with at most \(k\) hybrid vertices, so its mask has at most \(k\) bits. The undirected DFS parent edge identifies the parent block of a vertex. Collect and merge at most \(k+1\) intervals per row. The number of incidences is linear in the graph size. Array indices suffice for the incidence masks and their endpoints. This is linear for fixed \(k\) even with unbounded outdegree. Its bound follows from the block-local masks before any interval merge. A shallow star can have many partial runs when its alternating children are processed first. [Linear-time biconnected decomposition](https://doi.org/10.1137/0201010)

## Moment discrimination

Choose the native order with smaller observed spread as the reference. Assign its labels consecutive integer ranks starting at zero and append any labels exclusive to the other network. For a finite set \(B\), use the sums of \(x^j\) over its ranks \(x\) for \(0\le j\le 2s\), where \(s\) is the reference spread. The constant term counts every member of the set, including rank zero.

Suppose a reference cluster \(A\) is the union of \(r\le s\) disjoint half-open runs \([a,b)\). On integer points the polynomial
\[
 P(X)=\prod_{[a,b)} (2X-2a+1)(2X-2b+1)
\]
is strictly negative inside \(A\) and strictly positive outside. Exactly one factor pair is negative at a point of \(A\), and every other pair is positive. With no runs the polynomial is the constant one. For \(B\ne A\), each removed member of \(A\) and each added nonmember strictly increases the sum of \(P\) over the set. Equal moment signatures would make these sums equal because \(\deg P\le 2s\). Thus a matching signature identifies \(A\) among all finite subsets, regardless of the number of runs of \(B\) in the reference order. This is a one-dimensional separating-polynomial argument of the kind used in degree-\(d\) Chow uniqueness. [Degree-\(d\) Chow parameters](https://arxiv.org/abs/1811.03491)

For each native order, prefix sums of the same rank powers give an interval's contribution by subtraction. Add the contributions of its runs to compute every key. Radix-sort the combined keys, retaining their input side. In a group represented on the reference side, all occurrences match that reference cluster by the discrimination theorem. A group absent from the reference side contributes zero. Summing the smaller multiplicity in each group gives the multiset intersection size \(C\). For \(M\) total vertices, the output is \((M-2C)/2\).

## Word complexity

Let \(N\) be the number of distinct labels across the two inputs, \(M\) the total vertex count, \(E\) the total arc count and \(S\) one plus the larger level. Use words of \(\Theta(\log(2+M+E+N))\) bits. Dense label IDs can be supplied or obtained by radix sorting word-size labels. With variable-length labels, the cost of mapping the label encodings also counts toward the runtime.

A prefix value at degree \(j\) is at most \(N^{j+1}\), so it uses \(O(j+1)\) words. Successive powers use multiplication by a one-word rank. Table construction uses \(O(NS^2)\) word operations. Summing intervals for all keys uses \(O(MS^3)\) word operations. Each key has \(O(S^2)\) digits in a power-of-two base of order \(N\), using base two for tiny inputs. Stable counting passes group the keys in \(O((M+N)S^2)\) digit operations. Scanning the groups retains multiplicities. The block preprocessing uses linear work for fixed \(S\), as do the prefix and comparison stages.

The Python implementation takes topologically numbered adjacency lists and a dictionary of distinct labels on sinks. It implements the block-native construction and exact integer keys. The word-RAM analysis assumes integer identifiers and word operations. Python uses object allocation, arbitrary-precision integers and label dictionaries.

## Checks

Run `python check.py` for cross-order signature and distance tests against explicit cluster multisets. Run `python check_native.py` for exhaustive small rooted DAGs, independent reachability checks, adjacent blocks, high outdegree, and exact comparisons with repeated clusters. [Lean scope and standalone replay](LEAN.md)

The [randomized rectangle method](https://github.com/vltanh/phylogenetics-open-questions/blob/bada9b23a0cb9f7708201af3ddbc1de0a883b272/answers/packages/asano2012.2-certified-interval-rf/README.md) gives a separate exact certification algorithm with a retry bound. The [bounded-total-reticulation algorithm](direct.md) constructs keys directly from spanning-tree summaries.
