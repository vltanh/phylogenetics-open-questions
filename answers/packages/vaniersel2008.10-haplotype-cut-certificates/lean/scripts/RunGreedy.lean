import HaplotypeCuts.Greedy
import HaplotypeCuts.Examples

open HaplotypeCuts

-- The same executable function whose output is covered by the two new theorems.
-- Each output contains: cardinality, membership of every reference haplotype,
-- matched-pair count, unmatched-row count.
-- Expected: (4, [true, true, true, true], 2, 0).
#eval let z := greedy squareG Finset.univ
      (z.haplotypes.card,
        (List.finRange 4).map (fun i => decide (squareH i ∈ z.haplotypes)),
        z.pairs, z.unmatched.card)

-- Greedy need not be optimal: this input has optimum five, whereas this row
-- order produces seven haplotypes, including all five reference haplotypes.
#eval let z := greedy exampleG Finset.univ
      (z.haplotypes.card,
        (List.finRange 5).map (fun i => decide (exampleH i ∈ z.haplotypes)),
        z.pairs, z.unmatched.card)
