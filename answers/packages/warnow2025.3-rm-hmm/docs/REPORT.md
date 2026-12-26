# Formal assumptions and proof structure

The [proof map](../README.md) pairs the independent comparison targets with the manuscript. Challenge imports definitions only. Solution imports the implementation. The audit checks every declaration in the library and the Solution targets against the standard Lean axioms. Challenge uses proof placeholders for comparison.

## Ordered sites

The finite labels and explicit arc sets of Model retain every switching vertex. Bridge constructs the ranked graph and the correspondence of parent maps with switching choices. Relabel transports probabilities across a directed isomorphism, permitting reticulation reindexing and parent order reversal. Emission changes variables to differences modulo the alphabet size and proves normalization and the leaf distance formula.

Span and Hidden use the disjoint union of the hidden state spaces. Equal word laws imply equal masses of emission classes and equal stationary flows between classes. Paths, Anchor, Scale, Adjacent and Reconstruct recover the common scale, separate switchings and reconstruct the graph. Trim, Prune, Restrict and Extend verify the reduction of vertices, distances and isomorphisms. The finite-span argument and graph proof are internal to Lean.

The uniform window length is $2^{n-1}$. Model specifies a longer length and Window exposes the generic estimator. Frequency controls second moments of counts for overlapping windows, and Grid uses differentiability, rounding, compactness and the first successful stage. The limit concerns the probability of correct topology. The numerical parameters are identified at the population level. Evaluation counts are formalized, while rational representation and bit cost are analyzed in the paper.

## Independent loci

Maclaurin bounds the symmetric sum of column products. Cofactor controls the derivative along a line of probability tables and Optimal takes a right derivative at a diagonal table. The sharp bound $k/k^{k-1}$ implies the estimate with the larger constant in LogDet. The bias and tail bounds in the manuscript use the sharp constant.

Decoder converts population comparisons into the precise triple reader and proves a finite separation gap and lookup correctness from coverage and uniqueness. Recovery and Eventual prove finite and almost-sure guarantees. Main specializes to the lookup table. Allman, Baños and Rhodes supply the model-specific comparison and reconstruction theorems. The paper gives the genericity and enumeration arguments. Lean takes the resulting population comparisons and the table conditions as inputs.

## Polynomial decisions

Means applies concentration to the first $m^6$ observations per coordinate. It requires independent bounded observations in each coordinate with a common mean over time. Signs allows an error of $m^{-2}$ in each reported mean, applies a sign threshold of $1/m$, and proves the finite bound for all sufficiently large stages and eventual almost-sure correctness. The outer-measure formulation permits arbitrary reading functions within that error bound. The ordered rule requires acceptance of the true candidate and exclusion of every preceding candidate at the exact mean.

The paper supplies the population tests and ordering for the applications in Theorems 5 and 6. These use network enumeration, real quantifier elimination, the noncontainment result of Gross and coauthors, and Xu and Ané’s identification theorem. The triangle extension cites the restricted preprint result. The exact examples in [verify.py](../checks/verify.py) exercise small instances independently of Lean.
