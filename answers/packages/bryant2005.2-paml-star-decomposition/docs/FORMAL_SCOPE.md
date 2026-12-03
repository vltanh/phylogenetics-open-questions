# Draft Lean scope

| Manuscript claim | Lean target | Status |
| --- | --- | --- |
| Lemma 2, the likelihood expansion after optimizing pendant lengths and a nonnegative first split length | first_refinement_expansion | Proof unfinished |
| Lemma 3, exact coefficient bounds for the leading comparison | rational_certificate | Proof unfinished |
| Theorem 1, positive true lengths, incompatible first split and an open score neighborhood | wrong_first_split | Proof unfinished |
| Theorem 1, eventual almost-sure misselection and recovery probability tending to zero | inconsistent_under_iid | Proof unfinished |

The draft works with functions on the finite pattern set. It profiles real log scores over positive model laws. For the strictly positive inputs in the expansion and the small neighborhood used in the paper, zero-coordinate candidates have score negative infinity and cannot improve the maximum. Empirical laws eventually have full support by the finite-alphabet strong law.

The statistical theorem assumes the search preserves a uniquely improving first split. This is the property of the documented refinement sequence used for the failure result. Independent draws are specified by measurability, independence and their common JC69 pattern law. A measurable success event is used for the recovery probability. The rational Schur complement corresponds to successively subtracting the component along each remaining pendant direction.

The four library proofs and their Challenge counterparts remain unfinished. Solution references the same four library declarations. The Lean project was neither elaborated nor run through Comparator. The executable rational certificate and BASEML demonstration are separate evidence.
