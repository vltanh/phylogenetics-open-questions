# Selection and mathematical pivots

## Screened alternatives

The fourth-batch track considered the metric star-tree hardness question `wang1994.1`, arbitrary-tree approximation questions `ravi1998.1/.2`, and edit-center or sum-of-pairs parameter questions from `gramm2003-consensus`. Published median-string NP-completeness alone does not settle Wang–Jiang's metric MAX SNP-hardness question, so it was not repackaged as a resolution. The Gramm routes were not pursued once the direct Ravi–Kececioglu obstruction emerged; no result on those questions is claimed.

Previously treated Pevzner, Ukkonen and trace-greedy questions, the stalled indel reduction routes, and current PR overlap were excluded. This directory addresses a different question and a different algorithmic restriction.

## Why local medians can miss the global center

The initial idea placed a decoy near every allowed leaf subset while keeping a distinguished center moderately close to every leaf. Using an inside distance fixed at two thirds of the distinguished-center distance is insufficient for a factor-two lower bound: the algorithm may choose an input leaf, whose global score then approaches only four thirds of optimum. The final family lets the inside distance approach the center distance, represented by the integer scale `M−1` versus `M`.

The first metric sketch distinguished overlapping from disjoint decoy supports. This was unnecessary. Giving every pair of distinct decoys distance `2(M−1)` preserves all triangles when `M≥3`, simplifies the scoring table, and leaves the exact costs unchanged.

## Avoiding a finite-point-only argument

An argument about medians of alphabet points would leave longer ancestral words unchecked. The package defines ordinary gap-column alignments and proves a one-letter dynamic program equals their attained minimum. Any first word whose length differs from one pays at least one gap cost against each one-letter input. With gap cost `3M`, every such word is strictly worse than the distinguished one-letter center on every nonempty leaf subset. No word-length restriction is assumed in the median definitions.

## Strengthenings retained

- Every fixed subset limit `p≥2`, rather than only triples.
- The entire union of all tied medians, including singleton and pair medians.
- Exact candidate-pool characterization and exact attained objective values.
- A unique unrestricted optimizer over all finite words.
- An explicit finite witness for every rational factor `2−1/q`.
- The classical finite-n medoid upper bound, giving sharp supremum2 on stars.
- Positive integer metric costs, including the gap, with bounded positive-cost ratio.

The formula also treats variable `p`: when `M=n` and `p=o(n)`, the candidate ratio tends to2. A fixed alphabet encoding, fixed biological scoring, and algorithms that iteratively generate new labels outside the original-leaf pool remain outside this result. No computational-hardness claim is made.
