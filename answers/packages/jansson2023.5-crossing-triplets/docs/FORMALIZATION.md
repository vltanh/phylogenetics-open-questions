# Proof guide

The [manuscript](paper.tex) and [statement map](theorem-map.tsv) use numbered claims as the interface to Lean. The [target map](../checks/target-map.json) links those labels to proof declarations and the [Challenge](../lean/palomar/CladeTriplets/Challenge.lean). The [Solution](../lean/palomar/CladeTriplets/Solution.lean) imports the library proofs.

## Tree and weight conventions

[Defs](../lean/CladeTriplets/Defs.lean) uses a finite laminar family of nonempty subsets of `Fin n` containing the full label set and all singletons. A parent is the least strict container. An edge in `edges` has a proper internal child. A pair resolves against an outgroup when a clade contains the pair and excludes that outgroup. On increasing indices `shape` gives zero for a fan, then the values one, two and three for close pairs in lexicographic order. `tripleWeight` sums products over strictly increasing indices. Rational weights need no positivity assumption for the algebra.

## Sparse sums and scans

* [Dense](../lean/CladeTriplets/Dense.lean), [Arithmetic](../lean/CladeTriplets/Arithmetic.lean), [Telescoping](../lean/CladeTriplets/Telescoping.lean) and [Sparse](../lean/CladeTriplets/Sparse.lean) assign each resolution to the child of the lowest common ancestor of the triple. Containment chains telescope. Equality corrections prevent double counting. [Moments](../lean/CladeTriplets/Moments.lean) and [Paths](../lean/CladeTriplets/Paths.lean) give the carry and path decomposition and the sharp incidence bound. A path starts at the cover of a child and excludes the cover of its parent.
* [Comb](../lean/CladeTriplets/Comb.lean) represents suffix clades using keys `r i * n + i`. [Inversions](../lean/CladeTriplets/Inversions.lean) proves the distance increment under a stable last append. Keys may tie, including with the final key.
* [Sweep](../lean/CladeTriplets/Sweep.lean) uses a supplied interval order. A fine scan accepts shape one. A coarse scan excludes shape three. [Overlay](../lean/CladeTriplets/Overlay.lean) and [Work](../lean/CladeTriplets/Work.lean) account for the cut changes, gains and total removals. [Profile](../lean/CladeTriplets/Profile.lean) combines forward scans and reversed fine scans. [Results](../lean/CladeTriplets/Results.lean) identifies a reversed tree from its mirrored clades, so the interface can quantify over scan certificates.

## Shared fans and branching

[FanDefs](../lean/CladeTriplets/FanDefs.lean) and [BatchDefs](../lean/CladeTriplets/BatchDefs.lean) define majority events, cell weights, the restriction `needed`, work and prefix sums. [Vote](../lean/CladeTriplets/Vote.lean) uses ordered distinct triples to derive the moment identities. There are six orders per triple, accounting for the factor in `third_formula`, `repeat_formula` and `joint_formula`. The sorted total is `thirdWeight w univ`.

[Cells](../lean/CladeTriplets/Cells.lean) proves the majority inclusion and exclusion formula and locates a fan in a unique cell. [Batch](../lean/CladeTriplets/Batch.lean) shows that a pair with at most one internal child on each side and no common direct leaf child contributes neither shared fans nor equal resolutions. It gives the distance by subtracting both kinds of agreement from the total. [Estimate](../lean/CladeTriplets/Estimate.lean) bounds the sum of products of the local slot counts, proves the coordinate prefix identities and recovers the profile.

## Scope of verification

The [audit](../lean/scripts/Audit.lean) inspects library and Solution declarations and records dependencies between mapped proofs. [The route check](../checks/check_routes.py) compares them to the references in numbered proofs. Theorems on finite sums give exact mathematical outputs and bounds on path visits, cut removals and required cell work. The paper supplies tree representation, extraction of a common order, data structures, greedy subsequence optimality, asymptotic costs, example families and the implications of external literature. Neither the imperative Python code nor the packed rectangle routine is a Lean target. See [local verification](../SUBMISSION.md).
