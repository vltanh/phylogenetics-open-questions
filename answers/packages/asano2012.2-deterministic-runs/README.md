# Deterministic linear-time cluster comparison at every fixed network level

Asano, Jansson, Sadakane, Uehara and Valiente ask how quickly one can compare two level-k networks when both levels may exceed one. Each vertex contributes one occurrence of the set of leaves reachable from it, including a leaf's own label. The distance is half the multiset symmetric difference. Algorithm 3, Theorems 5–6 and §7 use the union of the two leaf alphabets. The compact orders of the two networks may differ. Section 4.2 assumes indegree two at each hybrid vertex. [Original, pp. 78, 84–89](https://doi.org/10.1016/j.ins.2012.01.038)

**Claim for `asano2012.2`.** Given independently ordered interval representations of spread at most `s` and `t`, exact comparison takes linear deterministic time in the number of vertices and labels for fixed spreads. Combined with the authors' Theorem 4 this gives deterministic linear time in the input graph size at each fixed level. The proof uses integer arithmetic on words large enough to address the input. The constants depend on level. For high levels the general bit-vector algorithm in Theorem 5 remains available.

## An equality test against every subset

Give the union of the labels the ranks 0 through n−1 in the first network's order, appending missing labels. For a set B define its signature as the sums of x^j over its ranks x for 0 ≤ j ≤ 2s. The zeroth sum is cardinality, including at rank zero.

If A consists of r ≤ s maximal runs [a,b) in this order, its signature determines it even among *arbitrary* subsets. Form the polynomial

```text
P(X) = product over the runs [a,b) of (2X−2a+1)(2X−2b+1).
```

On integer ranks it is negative inside A and positive outside. At a point of A exactly one factor pair has opposite signs. All factor pairs have equal signs outside A. For B different from A, removing a member of A or adding a nonmember strictly increases the sum of P over the set. Equality of the signatures would imply equality of these sums by linearity, since the degree is at most 2s. This proves the test, including the empty set with empty product 1.

The separating-polynomial argument is a finite one-dimensional instance of the threshold-function moment principle. Diakonikolas and Kane describe the corresponding degree-d Chow uniqueness theorem on the Boolean cube in §1. The monomial features and endpoints used here give a direct proof on ranks. [Degree-d Chow parameters](https://arxiv.org/abs/1811.03491)

## Computing the distance

1. Construct native leaf orders and maximal interval lists independently. Asano et al., Lemma 6 and Theorem 4, give spread at most k+1 and construction time O((k+1)e) for a level-k network. Use the smaller observed spread as s when choosing the reference order.
2. In *each* native order form a prefix-sum table per power using the same global rank for each label. Two prefix entries give each interval's contribution to a moment. Sum over the native runs. No conversion between permutations or expansion of the individual clusters is required.
3. Group both sides' signatures together. If a key occurs on side one, all occurrences with that key are the same cluster by the equality test. Keys found only on side two contribute zero to the intersection even if several second-side clusters share them. For each key add the smaller multiplicity. If their sum is C and the vertex counts are m₁,m₂, return (m₁+m₂−2C)/2.

Write M=m₁+m₂, E=e₁+e₂ and S=max(s,t,1). A jth prefix sum fits in O(j+1) words of Ω(log(n+M+2)) bits. Successive powers use multiplication by a one-word rank. Addition, subtraction and multiplication by one word cost O(j+1) word operations with ordinary multiple-precision arithmetic. The two prefix tables cost O(n S²) word operations. Evaluating all signatures costs O(M S³). Each signature has O(S²) digits in base a power of two of order n (use base two for tiny n). Stable counting sorts group all rows in O((M+n)S²) digit operations, using indexed access to word digits. Comparing equal adjacent keys takes O(M S²) more. Even extracting each digit by copying the entire component would cost only O((M+n)S³). Thus O(SE+(M+n)S³) word operations suffice using the published native construction. Common integer taxon IDs can be supplied directly or radix compressed. Reading arbitrary-length taxon names also charges their encoding length.

The executable accepts topologically numbered adjacency lists and a dictionary of distinct labels on sinks. It obtains its own spanning-tree DFS orders. For nodes with at most two children it merges sorted native lists. At a higher-degree node it inserts child intervals into a sparse segment tree, then reads off the union. This independently specified native construction costs O(SE log(n+1)) on arbitrary degrees. Each interval insertion touches O(log(n+1)) nodes outside subtrees already fully covered, and a partial node of the final tree contains a run boundary. Thus the executable gives linear time for binary networks at fixed level and a logarithmic overhead at unbounded degree, apart from Python object and label-dictionary costs. Taking a topological ordering of a supplied DAG is linear. The theorem's linear bound at unbounded degree uses the published preprocessing theorem.

## Related work and checks

PR 10 already supplies a randomized equality certificate for the same question using permutation rectangles. Its §7 also proposes a near-linear expected-time combination with sorting and a Fenwick sweep. The deterministic power signatures above remove the rectangle queries and random retries. The earlier result and its verification scope remain attributable to that package. A search of all PR titles and descriptions through #729, the local catalogue and primary literature on network RF and interval cluster comparison located no earlier use of this argument for these two-network inputs. [Prior package, inspected revision](https://github.com/vltanh/phylogenetics-open-questions/tree/01d62cb7579ad333f8bd2c0d0eb582ca576229a2/drafts/asano2012.2-certified-interval-rf)

Run `python check.py` in this directory. It compares signatures for all order permutations, subsets and relevant spreads through six labels, and compares the end-to-end distance against explicit reachability multisets for 1,500 seeded network pairs, in both directions and on the diagonal. The generated DAGs permit some redundant vertices and independent label sets. The proof gives the worst-case bound. The checks exercise the implementation. The Formal Phylogenetics catalogue supplied the question. OpenAI Codex developed the derivation, code and checks under the user's research direction. Independent review is pending.
