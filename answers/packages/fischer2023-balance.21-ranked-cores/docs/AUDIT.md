# Source and verification record

Fischer et al., Chapters 12 and 13, ask for closed counts of binary unlabelled shapes minimizing Colless and corrected Colless. Theorem 13.2 and Proposition 13.5 identify the minimizers and the counting recurrences. At fixed leaf count $n\ge3$ the correction multiplies the score by a positive constant. For $n=1,2$ the shape is unique. [Survey, pp. 135 and 145](https://doi.org/10.1007/978-3-031-39800-1)

Coronado et al., Proposition 4, count unordered shapes using the product for unequal optimal splits and unordered pairs with repetition for the equal split. Corollary 4 represents the minimum score by a Takagi sum. The question on pp. 2022 and 2034 concerns the graph of the count. Proposition 9 gives the minimum-Sackin property of minimum-Colless shapes. Remark 3 concerns the separate problem of leaf-labelled counts, where the weight of an unordered shape depends on its symmetry vertices. [Coronado et al.](https://doi.org/10.1007/s00285-020-01488-9) · [Sackin minimizers](https://doi.org/10.1007/s00026-021-00539-2)

## Mathematical scope

The marked-slot interpretation and binomial-basis count with algebraic or signed bit-word coefficients are established in the companion fixed-offset manuscript. The ranked-core construction contracts the one-child paths among marked slots and preserves height information only at occupied branching depths. Rank compression, an occupied-depth subset, and expansion by perfect unmarked subtrees give a bijection. This supplies a positive combinatorial interpretation of the same coefficients. The companion labelled-count problem shares the admissible marked-slot rule, then counts plane placements, transports their counts to fixed leaf labels, and studies a fixed-offset excess law. [Fixed-offset shape count](https://github.com/vltanh/phylogenetics-open-questions/tree/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/drafts/fischer2023-balance.21-colless-minimizer-count) · [Labelled offset manuscript](https://github.com/vltanh/phylogenetics-open-questions/blob/e1a3949e1349e0ed412726008f469e423280b580/drafts/coronado2020.3-labelled-offsets/docs/paper.tex)

Joining two minimizing shapes at equal size gives the count lower bound used in monotone convergence. The plane count gives a uniform upper bound. For an interior dyadic ray, a minimizer obtained by extending every leaf of a maximally balanced tree by a perfect four-leaf subtree has a twelve-leaf fringe with at least three replacement shapes. The multiset of same-size fringe shapes distinguishes the replacements. At power-of-two offsets only equal positive splits are admissible. The prefix recurrence follows by conditioning on root slack. Layered slack choices and the automorphism group bound give the sharp endpoint asymptotic. The manuscript gives the dyadic limit, the finite bounds and the comparison to Takagi. Regularity and fractal dimension of a profile on arbitrary real proportions remain open in this work.

`checks/check.py` compares the ranked formula, compressed counts and inequalities with direct optimization. `checks/review.py` independently derives the scores using the published triangle wave, reconstructs all minimum marked-slot orbits in its finite range, and checks the orbit-to-core injection and finite log inequalities through exact integer comparisons.

## Lean scope

| Target | Kernel statement |
|---|---|
| `ray_limit`, `positive_interior` | Convergence to the shifted supremum under positive counts, the doubling bound and bounded normalized logarithms. Positivity follows from an explicit finite seed and boundedness. |
| `representation`, `entropy_reflection` | Rescaling shifts the normalized sequence. Its entropy is invariant given the two limits. Reflection follows from the finite count reflection. |
| `powerRow_step` | The prefix-sum recurrence gives both quadratic growth bounds, with no count correspondence premise. |
| `entropy_interval` | The two logarithmic bounds on the limit, given exact correspondence between the row and the ray count and the ray convergence. |
| `takagi_endpoint`, `score_profile_ratio` | The exact Takagi sum and the vanishing ratio under the endpoint entropy asymptotic. |

The ranked-core bijection, the exact realization of the counting hypotheses by minimizing shapes, and the entropy endpoint asymptotic are manuscript results. The Lean definitions of trees, minimization and core coefficients give the literal model for the analytic targets. The normalized score uses an ordinary finite Takagi sum at a dyadic input.
