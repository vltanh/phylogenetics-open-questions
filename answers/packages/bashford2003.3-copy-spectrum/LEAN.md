# Lean statement draft

| Paper | Lean declaration in CopySpectrum | Unfinished proof |
| --- | --- | --- |
| Theorem 1 | cut_spectrum | Construct injections for consistent row and column assignments, and prove the rank and Gram polynomial identities |
| Theorem 1 | sector_entropy | Apply the entropy identity for a mixture of disjoint sectors |
| Theorem 2 | quartet_ranks | Factor terminal channels and prove the exact support rank using two further copies |
| Theorem 2 | recover_copy_groups | Deduce the equivalence with the pairwise support condition |

The two surjective maps used in the cut theorem describe exactly which private or shared source slots each side copies. The Gram characteristic polynomial records the squared Schmidt spectrum and zero multiplicities. The entropy declaration uses normalized within-sector probability vectors and their sector weights. A zero-weight sector can be filled with any normalized vector, as its contribution is zero. The paper gives these vectors by normalizing the Gram spectra of the nonzero blocks. That spectral-to-entropy bridge is outside the Lean statement draft.

The quartet theorem uses ordered row and column pairs for each quartet, an equivalent representation under matrix transposition or row and column permutations. The law and the terminal channel assumptions are explicit.

All four proof bodies remain unfinished. The Challenge copies the definitions and statements and the Solution forwards the statements to the library. Lean, Lake, and Comparator have yet to run.
