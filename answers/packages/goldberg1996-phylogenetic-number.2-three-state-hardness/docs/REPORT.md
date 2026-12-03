# Manuscript and Lean statement map

| Manuscript | Declaration in PhylogeneticNumberChallenge | Unfinished proof |
|---|---|---|
| Lemma 1, saturated projection | saturatedProjection | Contract zero-Hamming edges, compare the quotient size with the count of observed codes and prove connected fibers. |
| Lemma 2, construction | constructScaffold | Build the two-block prefix tree with the stated pendant flips, count components and verify Hamming separation. |
| Lemma 3, marked-fiber separation | separateMarkers | Lower bound the number of intervening fibers and assign every state-two witness a distinct attachment point on the proposed monochromatic path. |
| Theorem 4, reduction equivalence | reductionCorrect | Lift a perfect ancestral assignment by the hub construction, and reconstruct a perfect assignment from disjoint state spans in the main fiber. |

A tree in the draft uses increasing finite vertex indices and
root index zero. Labels are dependent vectors so each character has
its own alphabet. The input is a finite set of prescribed vectors.
The count of one state's components uses the root indicator and the
entries into its state, which counts exactly one highest vertex per
connected component.

The binary construction is stated by an existence theorem with its
explicit width. The prefix-side implementation and complexity bounds
are in the manuscript and checker. The reduction defines both
binary projection and ternary target rows. The draft focuses on the
mathematical equivalence, with certificate size, NP-completeness,
and the asymptotic cap proved in the manuscript.

Four library proofs and the four intentional Challenge holes remain.
Lean elaboration, kernel verification and Palomar Comparator were
deferred.
