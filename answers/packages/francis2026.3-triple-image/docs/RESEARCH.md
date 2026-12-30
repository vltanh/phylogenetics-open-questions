# Mathematical and formal scope

Francis and Semple's published §7, p. 18, asks for the image of the map from binary normal networks without near-sibling or near-stack reticulations to their complete sets of displayed rooted triples. Theorem 1.3 proves injectivity. Lemma 4.1 recognizes cherries, Lemmas 3.2 and 4.3 identify reticulated cherries and donor visibility sets on valid input, and Lemma 5.1 gives closure under reticulated deletion. Algorithm 1 in §6 recovers a candidate visibility set from a seed. [Francis and Semple](https://doi.org/10.1007/s00285-026-02483-2)

On realizable input every selected certificate is a true reduction. In a valid reticulated lift the old child of the donor subdivision is nonreticulate and has precisely the prescribed visibility set. Holders of that set lie on a single tree path, and the two near-reticulation exclusions force uniqueness of the holder in any valid lift. On arbitrary input an accepted replay constructs a member of the network class. Each lift preserves triples on the old taxa and checks equality of the complete new rows, including absent rows. These facts give completeness and soundness by induction. [Manuscript](paper.pdf)

The display routine specializes the resolved-state graph of Jansson, Mampentzidis, Rajaby and Sung, Lemma 2.3 and §2.1.3. Advancing the earliest active head makes all discarded vertices earlier in topological order than every continuing head. Terminal leaf heads remain for collision checks. Binary outdegree bounds the work per state, and the number of states is cubic in the vertices. The global bound uses a Boolean row index on the taxon roster. The Python prototype uses set membership and is checked against exhaustive switching enumeration on dense small tables and padded ladders. [Jansson et al.](https://doi.org/10.1007/s00453-021-00802-1) · [Python checks](../checks/verify.py)

The input is the complete table to be recognized on a specified roster. Extending incomplete observations has its own formulation in [francis2026.4](../../francis2026.4-incomplete-triples/). Van Iersel and Kelk characterize the related exact dense-triplet reconstruction problem for a fixed level bound. Bordewich, Linz and Semple study exact display sets of whole trees. [Bounded-level triplets](https://doi.org/10.1007/s00453-009-9333-0) · [Whole tree sets](https://doi.org/10.1016/j.jcss.2026.103811)

| Manuscript step | Lean declaration |
| --- | --- |
| §2, the candidate determined by a seed | `TripleImageChallenge.candidate_from_one_seed` |
| Theorem 2, equality from preserved and checked rows | `TripleImageChallenge.replay_rows_complete` |
| Lemma 3, the topological ordering of discarded vertices | `TripleImageChallenge.forgetting_frontier_vertex` |
| Lemma 1, uniqueness of an incoming edge given a singleton visibility class | `TripleImageChallenge.forced_visibility_arc` |

The [axiom audit](../lean/scripts/Audit.lean) uses only `propext`, `Classical.choice` and `Quot.sound`. Lean, NanoDa and verified Con-Ron accept the [Comparator](../lean/palomar/TripleImage/comparator.json) exports. The mathematical arguments for singleton visibility, preservation of the network class, graph reachability and the full image theorem are in the manuscript.
