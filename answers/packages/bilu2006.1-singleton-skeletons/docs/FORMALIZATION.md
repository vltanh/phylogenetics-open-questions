# Formalization scope

- [Regions and branching](../lean/SegmentSkeletons/Results.lean) proves that a monotone region assignment is constant on strong components, a cyclic list of strict forward precedence inequalities requires a pair of distinct column ranks, and a witness set meeting every feasible alignment yields the exact maximum over exclusion children.
- [Class scores](../lean/SegmentSkeletons/Scores.lean) proves the score upper bound from independent long and singleton optima and exactness for a feasible compatible merge. It also proves the uniform singleton score formula and additive optimum composition when region restriction and concatenation preserve feasibility and scores.
- [Supersequences](../lean/SegmentSkeletons/Supersequence.lean) proves the exact vertex-cover threshold for words containing both orders of every edge and every alphabet symbol.

The manuscript supplies the graph contraction and eligibility argument, the SCC construction and local feasibility, the connection from cycle ranks to concrete quotient witnesses, the running-time analysis, the two-row gap, and the common-anchor NP-completeness reduction. The synthetic executable checks exercise those constructions. The [Challenge](../lean/palomar/SegmentSkeletons/Challenge.lean) declares the targets, and the [Solution](../lean/palomar/SegmentSkeletons/Solution.lean) imports their proofs.
