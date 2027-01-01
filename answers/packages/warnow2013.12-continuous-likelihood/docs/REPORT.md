# Formal audit of continuous phylogenetic likelihood

The [proof guide](../CLAIM_MAP.md) associates statements in the [article](paper.pdf) with declarations. The proofs are finite. In particular the power of the sample bound is a consequence of the tree specialization in the article.

## Definitions and hypotheses

An alignment is a function from site indices to patterns on the labelled leaves. A site law is a nonnegative function of total mass one. Independence gives product likelihood and a finite sum for event probability. A topology has a set of fitted laws and a score defined by a real supremum. Empty sets are excluded from competition. Bounds on scores do not require a fitted maximizer.

The library represents a tree by the sides of its splits for the combinatorial test, by rooted sides of a distinguished edge for the generating law, and by deterministic functions of independent draws for the fitted laws. A side has a pair connecting it across each nontrivial cut. Pair factorizations express conditional independence in the fitted family. They must hold on the entire space of stochastic rows. The proof on paper roots the tree, samples a child state per possible parent state and discards unused rows. It derives the quartet identities by factoring through the central path, including zero-probability states.

## Finite bounds

The split lemma uses maximal sides missing a given pair. The induction for short pairs chooses nearby leaves in the children of every fork. The comparison of determinants divides by the true arm factors and uses a product identity for the competitor. This avoids a nonsingularity condition on competing transitions. A separate induction over columns proves the determinant estimate.

The likelihood proof rounds every row and normalizes it, counts integer tables, sums over hidden choices and compares the square root of product likelihoods. Both the competing supremum and the improvement over the generating likelihood are bounded. The consensus theorem proves that the true topology qualifies and that every protected split belongs to the intersection, with a bound on the complement of this joint event. The numerical bound on the sample size uses an explicit upper bound on the inverse squared separation, the dimension and the logarithm of the number of candidates.

For a fixed alphabet the count variance controls the scaled squared residual. The same residual bounds all likelihood ratios from above. In the mixture inequality the total variation separation is an input. The proof computes the second moment of a reset mixture and transfers an event from that mixture to the original law by Cauchy–Schwarz.

## Scope and verification

The Markov representation, degree count, root suppression, path formula for Jukes–Cantor and paralinear lengths, tree interpretations of splits and the use of compactness for closure are mathematical arguments in the article. So are the conversion to a polynomial in the leaf count, the choice of local alternative on a particular tree and the necessity and sufficiency arguments using limits. No theorem is imported as a project axiom. The independent numerical examples exercise concrete instances and are outside the formal proof.

The [paper references](paper_routes.tsv) include equations used within proofs and the unnumbered main theorem. The [dependency comparison](route_differences.tsv) records where an intermediate theorem takes a proved bound as input, where it is supplied and where the formal result stops. The independent [Challenge](../lean/palomar/ContinuousLikelihood/Challenge.lean) has template proofs. The library and [Solution](../lean/palomar/ContinuousLikelihood/Solution.lean) contain the proofs. The audit checks dependencies against the standard axioms of Lean. Comparator compares the statements and the definitions, and the export checks use Lean, Nanoda and verified Con-Ron.

## Context and further questions

[Earlier likelihood analyses](../SOURCE_AUDIT.md) use bounded grids or restricted continuous fitting domains. Normalized rounding and quartet comparisons have independent histories. The probabilistic estimates here concern unrestricted fitting on each topology. The proof pays for the entire rounded family even if competitors differ only locally. Whether a local comparison gives logarithmic sample size in the continuous short-branch regime remains open. The fixed-alphabet argument depends on the size of the pattern space. It does not give a small tolerance uniformly over growing trees.
