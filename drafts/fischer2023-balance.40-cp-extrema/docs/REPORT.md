# Source and checks

Fischer et al. ask specifically for closed formulas for both extremal ranks of binary rooted trees in the fact sheet on p. 243. The main repository records asymptotics and recursions. A search of all PR states for the question ID and Colijn–Plazzotta returned the existing literature entries and the expectation/variance package (#640). Its finite rank order and moment results concern a different question.

Theorem 1 converts the published leading scales to all-index floor identities and gives their first vanishing additive correction. The periodic factor in the minimum involves the earlier ranks. Theorem 2 also gives a finite sum without that dependency and computes the minimum modulo any fixed odd integer from the binary digits. The multinomial sum is an exact formula and can require much more work than the published recurrence.

The standard-library Python check compares both extrema against direct shape rank sets for 1–15 leaves, the minimum's sum for 1–47 leaves, the maximum's sum for 2–7, and the residue machine for six odd moduli including composites through 8,192 leaves. It verifies the exact rational comparison inequalities used in the floor proof for these 8,192 minima and for maxima through 15. The checks do not independently evaluate the entire infinite periodic series.

Tectonic rendered the two-page PDF. Palomar's metadata loader and static Lean source inspection passed. All eight Challenge, Solution and implementation theorem signatures were compared as text. The implementation contains eight explicit unfinished proofs. Lean compilation, kernel audit and comparator execution are deferred.
