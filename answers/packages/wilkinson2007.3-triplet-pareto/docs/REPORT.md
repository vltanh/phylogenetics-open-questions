# Scope and mathematical checks

## Questions and objective

The Appendix of [Wilkinson et al. (2007)](https://doi.org/10.1080/10635150701245370), pages 336 to 337, discusses triplet fit in the consensus setting. Write `xy|z` for a cluster containing `x,y` and excluding `z`. Each input occurrence contributes one unit if the output displays that resolution. Multiplicity matters.

- For `wilkinson2007.3`, a single violating optimum suffices. On six taxa the conflicting tree ties the input trees. On every larger leaf set a profile forces all optima to contradict a specified unanimous triple. Tie-breaking cannot repair that example.
- For `wilkinson2007.6`, co-Pareto excludes a triple absent from every input. Sub-Pareto excludes a triple contradicted by every input. Binary trees on a common leaf set resolve each three-set, so these tests coincide here. The examples force a conflicting triple even in the strict consensus obtained by intersecting the maximizers' cluster families.

The example on five taxa splits the votes between the alternatives to the unsupported resolution. Requiring the same alternative in every input gives the stronger unanimity condition. The [quartet result of Lafond and Scornavacca](https://doi.org/10.4230/LIPIcs.CPM.2017.28) concerns unrooted quartet votes. No quartet optimality statement is used in the proof.

## Model and limits

A rooted topology is determined by its proper clusters, meaning those with at least two members and an outsider. The hierarchy model leaves the root and singletons optional. Adding them cannot affect triplet scores. The proofs for the examples bound all laminar families and identify the proper clusters of maximizers. In particular a common cluster witnesses the strict consensus conclusion.

The lower bounds use binary trees on identical leaf sets. Names can be permuted to make the distinguished resolution `01|2`. The Lean statements use masks for consecutive labels starting at zero. The input list may have repetitions and is nonempty. Through six taxa there is a binary optimum preserving all unanimous triples at once. If an optimum violates one, distinct input topologies are optimal with frequency at least $2/15$ each. The [classification](../lean/TripletPareto/Classification.lean) gives the exact support and score tests for the displayed witness. Relabelling treats every exceptional pattern. The [independent checks](../checks/verify.py) compute the matrix from overlaps and test all profiles with distinct inputs on that support.

The family on `n = 5 + r` labels substitutes a rooted caterpillar of `r` copies for leaf 5. The full canonical objective scores every resolution against the input multiplicities. A proof identifies its supported requests with the old-label block, the single-copy blocks and the unanimous extra requests. A split inequality limits each single-copy score to 20 and forces the needed resolutions at equality. The resulting sharp absolute deficit applies to this family.

## Finite certificates

The tree syntax permits empty branches with empty masks. The split proof covers these branches. The pattern table is checked against disjoint-split equations. Structural induction and realization by decreasing mask prove both directions of the enumeration.

The integer mixtures compare each violating pattern with a combination of permitted competitors, independently of the profile length. Linear programming can find the coefficients. Their validity follows from exact inequalities checked by the Lean kernel. The base-`2^24` calculation tests the digit bound and compares remainders recursively. It never infers a coordinatewise inequality from the order of the packed integers alone.

## Independent checks

The [Python suite](../checks/verify.py) reads the input trees and certificate data, computes displays from clade sets and reconstructs tree lists with a different split order. It tests both split tables and checks each mixture by counting shared bits directly. For the examples on five, six and seven labels it enumerates contractions of every binary tree and intersects the winning cluster sets. A subset dynamic program tests further members of the copy family, computing the unrestricted optimum, its binary multiplicity and the optimum excluding the rival.

The [recorded output](../checks/verification.json) is reproducible without an optimizer. The calculations concern the exact objective. They make no claim about statistical consistency, empirical frequency, novelty or human peer review.
