# Lean scope

| Declaration in `TreeCapacity` | Manuscript correspondence |
| --- | --- |
| `resourcePackingBound`, `overloadedConcentratedResource` | Finite resource inequality and concentrated overload witness |
| `overlapConditioning`, `packedCandidateWithinBudget` | Conditional projected minima and the common-budget inequality |
| `stagePreservation`, `exactBudgetRestriction` | Induction on stages and preservation of the global optimal value |
| `starAnyPairPacking`, `starUniformTriples` | Pair and triple certificates for the first-only star prefix |
| `binaryStarHasNoFixedPairWeights` | Failure of fixed pair mismatch weights to express the binary star cost |
| `weightedProjectionMultiplicity`, `linearEmissionShift` | Fixed pair multiplicity and constant shift for signed linear costs |

The finite resource model takes projected costs bounded by the sum of their charges. The stage theorem assumes the per-stage preservation implication. The [manuscript](paper.pdf) proves these hypotheses for ancestral hulls and full-alignment prefixes, and the reference solver implements the sparse forward and backward passes. The Lean proofs use real costs, with nonnegativity stated where required.
