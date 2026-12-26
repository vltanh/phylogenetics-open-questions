# Source and verification scope

Knüver and Fischer ask for a direct nonrecursive count of the Colless minus Sackin minima in Section 4. Lemma 1 relates the score to the smaller-child sum. Proposition 4 and Remark 3 give the optimum via the echelon tree and prefix popcount, Proposition 5 gives uniqueness at powers of two, and Theorem 3 and Corollary 2 supply the root partitions and count recurrence. The article also gives a direct construction of an echelon tree. [Knüver and Fischer](https://doi.org/10.1007/s00026-026-00860-8)

Coronado, Fischer, Herbst, Rosselló and Wicke give the Colless minimum and its allowed root partitions. Their Proposition 9 implies that the associated splits obey the Sackin bounds used in the dyadic calculation. The constant-term and multinomial formulas assign strictly decreasing child sizes and incorporate the symmetry of equal children. [Coronado et al.](https://doi.org/10.1007/s00285-020-01488-9) [Gessel](https://doi.org/10.1016/j.jcta.2016.06.018)

The finite checker uses the initial values printed with Corollary 2 of the published article. The ten-leaf root partitions are (8, 2), (6, 4) and (5, 5), which contribute 1, 2 and 3 shapes. The total of 6 agrees with direct enumeration and the Lean finite count. The article identifies OEIS A397642 as the index for this sequence. [OEIS entry](https://oeis.org/A397642)

Lean verifies the shape encoding, the score and equal-child identities, and finite count and partition comparisons. The general multinomial derivation, dyadic partitions and exact polynomial degrees are proved in the manuscript.
