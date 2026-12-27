# Proof map

The [paper](paper.pdf) and [Lean project](../lean/README.md) use the same directed-graph model. [Challenge](../lean/palomar/CharacterAnchors/Challenge.lean) and [Solution](../lean/palomar/CharacterAnchors/Solution.lean) share declarations of the objects being compared. The [formalization metadata](../lean/palomar/CharacterAnchors/formalization.yaml) lists the theorem targets in [Comparator order](../lean/palomar/CharacterAnchors/comparator.json).

## Data and assumptions

[Defs.lean](../lean/CharacterAnchors/Defs.lean) represents a network on `Fin n` by its root, directed arcs, observed set, mutated genomes and originating genomes. A genome is a finite set of natural numbers. Distinct binary characters can be numbered arbitrarily. `GraphAxioms` expresses (A1) using reachability, absence of directed cycles and redundant arcs, inclusion of the required samples, and a normal path to an observation from every vertex. Normal paths include trivial paths and require indegree at most one after the start. Each vertex reached by an arc has indegree at least one.

`MutationalAxioms` encodes (A2) with parental contributions expanded as intersections. `SimpleHomoplasy` combines (A1) and (A2). `AtMostTwo` is (A3), `PositiveNormals` is (A4), `SeparatedParents` is (A5) and `ParentalLoss` is (A7). `ActiveParents` is the paper's condition (P). `Temporal` means that times increase strictly on arcs and co-parents have equal times. The tests operate independently of (A6) and (A8).

[SearchDefs.lean](../lean/CharacterAnchors/SearchDefs.lean) describes a table on `Fin k` and the sampled placement. The predicate `Fits` requires an injection, equality of the root and observed set with the designated images, equality of observed genomes, and (A1) through (A4). The predicates `Cross` and `Isolated` concern supports. The existence of a crossing is a separate hypothesis of the isolated recognition theorem. The orientation test uses strict genome inclusion. The equivalence for a terminal hybrid requires the full-transmission inclusion in addition to its graph conditions.

## Statements and dependencies

The files below are in [CharacterAnchors](../lean/CharacterAnchors). The library uses the `CharacterAnchors` namespace. The comparison interfaces use `CharacterAnchorsChallenge`.

| Paper | Proof files | Verified conclusion |
| --- | --- | --- |
| Lemma 1 | Paths, Origins | The origin is the most recent common ancestor of the nonempty support. The normal-path formula recovers carriers. Subtracting the union of parental genomes recovers origins. |
| Lemma 2 | Anchors | Singleton support characterizes a mutation originating at a leaf. The private and origin sets agree there. |
| Lemma 3 | Anchors, Pools | At a hybrid leaf each pair support locates a parent by a normal path. Distinct labels force distinct parents. Parental sampling gives the direct arc. |
| Theorem 4 | Pools | Under the pool promise, sole carriers force parents. Inheritance and coverage put the true parent set in the candidate lists. |
| Lemma 5 | Crossings | A hybrid exists exactly when observed supports cross, given (A4). The witness is obtained from a hybrid with normal parents. |
| Theorem 6 | Isolated | A crossing of the prescribed form and empty private sets at the indicated labels force the hybrid, both parents and their child sets. |
| Lemma 7 | Orient | Separation implies activity under normal positivity. Strict containment orients the support under activity. |
| Theorem 8 | Orient, Fork | The observable pattern forces the entire terminal configuration. Its converse uses transmission from both parents. |
| Proposition 9 | FiniteCheck, Witnesses, Internal | Concrete networks realize hidden-parent ambiguity, a hybrid parent, activity ambiguity and an internal hybrid with an isolated crossing. |
| Theorem 10 | Insert, ExtendGraph, ExtendSites, Attachment | The extension criterion holds for arbitrary backbone parents. The sampled single and pair tests follow as special cases. |
| Lemma 11 | Bound | Normal witnesses from the root and the parents of a first hybrid bound the number of hybrids. The sampled root contributes an outgoing arc in a nontrivial graph. Degree sums and distinct origin supports bound the graph size. The explicit graph in `attainedBounds` attains both size estimates. |
| Theorem 12 | Search | The decoration is unique on a given graph. The bounded predicate is equivalent to existence over all network sizes. A sampled triple is certified exactly when explanations exist and all have that triple. |

The [manuscript references](paper_routes.tsv) and [audit](../lean/scripts/Audit.lean) compare dependencies through intermediate lemmas. Shared elementary facts about normal paths, origins and witnesses precede the corresponding numbered arguments in the paper.

## Interpretation of the proofs

* `Extends` identifies every old vertex by an injection into `Fin (n+1)`. Its complement is the fresh leaf. The graph proof constructs the extension using the last index and verifies that paths between old vertices are unchanged.
* The explicit graphs use checked finite reductions with `decide +kernel`. The library proves `ShortGraph` implies the general graph conditions, using a time assignment and observed normal children of hidden vertices. The hidden-parent example verifies temporal assignments. The observation about the failure of (A6) is an inspection of the pictured arcs.
* `decorate` uses the most recent common ancestor and the normal-path carrier formula. The definition is noncomputable in Lean. `Search` quantifies over a finite set of sizes, placements and parent assignments. The mathematical equivalence holds for any predicate on indexed networks. Applying it as an algorithm requires an effective predicate. The query `HasParents` uses only finite parent sets and the placement.
* The Python implementation, complexity bound, traversal by longest-path depth, rejection rules and finite test results are outside Lean. The relation to the source stem function and the interpretation of the examples under its reconstruction hypotheses are paper arguments.
