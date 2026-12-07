# Manuscript and Lean scope

| Manuscript result | Lean coverage |
| --- | --- |
| Section 1, minimum mutation distance | The shared definitions use minimum Hamming distance of codons compatible with the two amino acids. The published paper applies the resulting score to cytochrome c. |
| Section 2, generator and fixed rates | `standard_partitions`, `reversible_single_nucleotide_generator`, and `nonsynonymous_rates_fixed` check the translation-compatible partition, connected one-nucleotide graph, reversibility, and the fixed nonsynonymous rates. |
| Theorem 1, translated pattern law | `common_quotient` proves the generator and matrix-exponential identities. `protein_pattern_law` lifts finite-tree likelihoods through this common quotient for arbitrary rate schedules on the edges. |
| Theorem 1, stationary count and range | The formal expectation uses the matrix integral of endpoint-restricted moments. The manuscript cites the continuous-time jump-count interpretation and adds the path expectation between tips. |
| Proposition 1, conditional correction | `calibrated_histogram_correction` proves the finite histogram identity for supplied class probabilities and restricted first moments, including classes of zero probability. The manuscript gives the probabilistic interpretation of these inputs. |
