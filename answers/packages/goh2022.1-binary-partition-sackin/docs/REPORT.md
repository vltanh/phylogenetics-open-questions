# Question and source bridge

The catalogue row goh2022.1 refers to Section 3.1, p. 5 of Goh, Fuchs and Zhang. Definition 1 sums the number of descendant leaves over internal vertices. Summing the same (proper ancestor, leaf) incidences by leaf gives its depth in edges. Each rooted binary unlabelled non-plane shape has unit weight. Equations (4) and (5) have an extra half-size term when the leaf count is even. This draft recovers both equations by differentiating its profile identity at one. [Author manuscript](https://web.math.nccu.edu.tw/mfuchs/Sackin-Colless-final.pdf)

The paper's Theorem 2 gives an asymptotic mean over shapes. Its Theorem 6 concerns labelled trees and its average weights shapes by their numbers of labellings. Billey, Konvalinka and Matsen give the unweighted number of shapes by a finite sum over binary partitions in Theorem 2, p. 242. Gessel derives coefficients for arbitrary powers of the complement of the shape series in Theorem 6.1, pp. 12–13. Allowing an exponent at every dyadic substitution gives Lemma 2 here. The marked-leaf equation then gives Theorems 1 and 3. [Billey–Konvalinka–Matsen](https://matsen.fredhutch.org/papers/Billey2017-ci.pdf) · [Gessel](https://people.brandeis.edu/~gessel/homepage/papers/tanglegrams.pdf)

A public draft by Charles C. Norton uses a Catalan generating function in Appendix A.1. Its displayed expression for Q has coefficient 2 at degree 2, and coefficient 10 at degree 3, whereas the only unordered three-leaf shape has depth sum 5. The displayed ordered-tree argument does not give this row's answer. Repository draft and historical PR indexes and live open/closed PR searches for the question ID, Goh with Sackin, and Sackin with binary partitions returned no previous package answering this row. These searches establish no priority beyond the sources identified. [Public draft](https://github.com/CharlesCNorton/unified-tree-theory)

## Lean and verification

| Statement | Target | Representation |
| --- | --- | --- |
| Canonical shape enumeration | shapes_exact | The constructor is an ordered pair. Recursively sorting children by their injective natural pairing codes gives one representative per unordered shape. A tree of n leaves has height at most n−1. |
| Theorem 1 | total_formula | A finite sum over all canonical shapes of n leaves equals the signed difference of the dyadic sums. |
| Lemma 2 | product_coefficient | Units have coefficients fixed to those of 1−B at the specified substitution. Integer powers accommodate negative exponents in the depth formula. A bound on the support is explicit. |
| Theorem 3 | profile_formula | Leaves at depth d include both children of an isomorphic pair. Bounded tuples encode the weak compositions and binomial expansion. |

All four implementation declarations end in `sorry`. The four corresponding Challenge placeholders are intentional, and the Solution delegates to the implementation. The profile series manipulation is a paper proof. A kernel formalization still needs the unordered-pair generating equation, binomial expansion in the power-series ring and coefficientwise substitution. Neither the exact arithmetic nor the source-only Palomar checks establish elaboration or proof correctness.

The standalone source has the Lake project at its root. To check a future completed version from that root use `lake build`, `lake env lean scripts/Audit.lean` and `lake env lake comparator --config=palomar/SackinShapes/comparator.json`. In the question package these commands run under `lean/`.
