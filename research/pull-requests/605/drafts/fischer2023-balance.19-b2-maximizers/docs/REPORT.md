# Mathematical and formal audit

The source asks for unlabelled rooted tree shapes at a given leaf count. Unary vertices are excluded. Every orderless same-tree of leaf weight one satisfies these conventions. Its children have equal total leaf weight at every vertex. This is exactly the condition for a uniformly chosen outgoing edge at each internal node to reach each leaf with equal probability. A289078 defines the class and A289079 supplies its count, including the divisor formula. The height refinement in Theorem 2 and the binary orbit count in Theorem 4 are separate contributions. [Wiseman's inductive definition](https://oeis.org/A289078) · [Original sequence](https://oeis.org/A289079)

Bienvenu, Cardona and Scornavacca prove the binary depth characterization in Theorem 2.3(ii). Their Remark 2.4 and the proof of survey Proposition 11.5 identify binary maximizers with Sackin minimizers. The survey provides a recursion. The companion PR gives the closed matrix sum and a polynomial-in-height interpretation. The paper includes its proof, with the case of one marked leaf and zero ranks. [Article](https://doi.org/10.1007/s00285-021-01662-7) · [Survey](https://doi.org/10.1007/978-3-031-39800-1_11) · [Companion PR #602](https://github.com/vltanh/phylogenetics-open-questions/pull/602)

| Mathematical statement | Lean target or definition | Proof status |
| --- | --- | --- |
| Unordered shapes and finite extremal classes | `code_iff`, `finite_max_codes` | Both open |
| Global entropy maximizers are the unit-leaf same-trees | `maximum_iff_same` | Open |
| Singleton and divisor recurrence | `count_one`, `count_step` | Both open |
| Cumulative counts by height and height support | `height_one`, `height_zero`, `height_step`, `height_support` | All four open |
| Uniqueness, products of two primes, squares and cubes | `unique_iff`, `semiprime_count`, `prime_power_counts` | All three open |
| Closed formula for all binary maximizers, including powers of two | `binary_closed`, `power_of_two` | Main proof open, power-of-two script uncompiled |

The Lean model encodes rooted isomorphism by sorting the child codes at every node. The explicit inductive isomorphism permits arbitrary child permutations. The code-invariance and completeness bridge awaits proof. For each leaf the code records the product of the degrees of its proper ancestors. The entropy then sums the exact real-valued Shannon terms over all leaves, including repeats of the same denominator. `IsMax` compares this entropy against all trees of the specified size and class. The multinomial count uses unordered multisets. The bounded-height count restricts the globally maximizing family. The finite ranks, permutations and diagonal convention in the binary formula follow the standalone Sackin source. The complexity estimate for the evaluator is in the manuscript.

The PDF built with Tectonic. The standard-library Python check independently generated shapes, computed each binary entropy as a rational number, tested every height cutoff through twelve leaves, and summed the defining matrix formula for small offsets. The source-policy inspector, registry metadata loader, equalities of target signatures and comparator-name sets were checked statically. Lean compilation, the kernel audit, comparator execution and registry preflight remain deferred.
