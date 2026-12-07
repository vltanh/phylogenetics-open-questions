# Gaussian probabilities of neighbor-joining histories

Eickmeyer and Yoshida ask how neighbor joining behaves under independent Gaussian errors in the pairwise distances. Xi, Xie, Yoshida and Forcey derive the two distinct cherry-history regions for a fixed five-taxon tree and integrate their probabilities under independent centered errors of common variance. Their example specifies the mean tree metric and takes every branch length to be one. [Original §6, Question 1](https://doi.org/10.1007/978-3-540-85101-1_7) · [Proceedings, §§4.1 to 4.3 and Fig. 4(a)](https://vbn.aau.dk/ws/portalfiles/portal/871078881/Proceedings.pdf) · [Author preprint](https://arxiv.org/pdf/1507.08734v1)

## Conditional history probabilities

Fix a mean distance vector \(d\) and independent centered errors with strictly positive variances \(\sigma_e^2\), one coordinate for each unordered taxon pair. The resulting dissimilarity \(X\) has law \(N(d,\Sigma)\), where \(\Sigma=\operatorname{diag}(\sigma_e^2)\). The same history argument permits any positive-definite Gaussian covariance. A nonzero error mean is included in \(d\).

At a stage with \(m\) current labels, write \(r_i=\sum_jD_{ij}\). The neighbor-joining score and reduction when joining \(a,b\) are
```math
Q_{ab}=(m-2)D_{ab}-r_a-r_b,\qquad
D_{(ab),c}=\tfrac12(D_{ac}+D_{bc}-D_{ab}).
```
Other retained distances are unchanged. Both expressions are linear. Along any specified history, compose the preceding reduction maps with each next score to obtain linear forms on the original distances.

Choose the least pair in a fixed order among equal minima. The region for a candidate \(i\) requires \(Q_i\le Q_j\) for all candidates and \(Q_i<Q_j\) for each earlier candidate. Intersect these requirements along a history. They give measurable cells and each input belongs to exactly one cell. An earlier candidate with an identical score form makes the later candidate's cell empty. This rule resolves complementary pairs at the four-label stage.

If two score forms are distinct, their difference is a nonzero linear functional. Its variance under a Gaussian law with positive-definite covariance is positive, so the equality hyperplane is null. After excluding histories forbidden by permanent ties, strict comparisons can be replaced by weak comparisons with equal Gaussian mass. If \(A_h\) stacks the pulled-back comparison rows using the sign competitor minus selected, the history probability is the nonnegative-orthant probability of \(N(A_h d,A_h\Sigma A_h^{\mathsf T})\). This image law can have singular covariance. The probability of a topology sums the masses of the histories with that output. The result is conditional on \(d\) and \(\Sigma\).

## Exact checks

Run `python -B checks/verify.py`. The checker derives the printed five-taxon inequalities by exact NJ reduction and checks the redundant rows. It compares direct execution with the unique accepting history cell on rational inputs, including ties, and checks the unequal-variance pullback and invariance under shifts of pendant distances. The row-sum equalities in the published cone representation choose a representative perpendicular to the shift space. The pulled-back inequalities apply to the original Gaussian coordinates.

The [Lean claim map](CLAIM_MAP.md), [proofs](lean/GaussianNJ/Main.lean), and [standalone archive](palomar-source.zip) cover the linear stage formulas, deterministic measurable cells, exact history-mass decomposition and null ties. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean`.

The-Anh Vu-Le directed the research. OpenAI Codex developed the history-cell derivation, checker and formalization.
