# Further strengthening: arbitrary fixed gene-topology weights

This note records a symmetry argument beyond the current Lean theorem. It is not
a numbered result in the paper or a Palomar target. The missing formal step is a
finite permutation action on the fifteen topology classes and its orbit-sum identity.

The proved obstruction concerns positive weights that depend on gene-tree shape.
The same calculation suggests a stronger statement: **no fixed, nonzero,
nonnegative weighting of the fifteen labeled gene topologies can give universal
quartet consistency**, even when the weights depend on taxon names.

Let `C = (((0,1),2),3)` and `B = ((0,1),(2,3))`, with both internal survival
probabilities equal to `9/10`. For each of the 24 taxon permutations `π`, let
`Dπ(w)` be the weighted population score of `πC` minus that of `πB`, when the
species tree is `πC`. Write `Wcat` and `Wbal` for the sums of the arbitrary
nonnegative gene weights over the twelve caterpillar and three balanced topologies.

Equivariance of the coalescent law and recursive cost gives

\[
\sum_{\pi\in S_4}D_\pi(w)
=\frac{209}{2000}W_{\mathrm{cat}}
 +\frac{2571}{2500}W_{\mathrm{bal}}.
\]

Indeed, each caterpillar gene topology has a stabilizer of size two and each
balanced gene topology a stabilizer of size eight. The proved shape-weight
contrast has coefficients `1881/2000` and `23139/10000`, with an overall
denominator of 18. Multiplying by the stabilizer sizes gives the displayed
coefficients. Every term on the right is nonnegative, and at least one is
positive for a nonzero weighting. Therefore at least one permuted species tree
has a strictly better balanced rival.

This argument would replace shape invariance by a finite family of counterexamples
with the same two positive branch lengths. It does not assert that one fixed
labeled species tree defeats every label-dependent weighting. It also does not
cover weights estimated from the observed gene distribution or candidate-dependent
weights such as the proved two-sided correction.

The current `Relabeling.lean` supplies the injective-label invariance of tree costs,
shape weights, corrected sample sums, and pushed-forward expectations. Remaining
work is to connect the 24 permutations to the fifteen canonical topology indices,
verify the two orbit sizes, and certify the displayed finite sum for arbitrary
weights. Until that is done, this note is a mathematical derivation awaiting the
same formal standard as the paper.
