# Status: Partial

## Established

The paper and Lean source drafts give the exact best score for every row budget
on the separated two-homopolymer family, including arbitrary word length,
unequal multiplicities, arbitrary new columns and every positive rational metric in the
specified two-parameter class. Literal frozen-profile preservation is modeled
separately from fixed-coordinate anchors. A proved anchor extraction and an
ordered attaining witness connect those models. The full-neighborhood targets
are `full_exact_budget`, `full_global_endpoint`, `full_local_iff` and
`full_integer_barrier`.

This supplies a limitation on bounded coordinated moves and an exact optimizer
for that family. It does not close the original open-ended design question.

## Remaining original directions

1. Design useful adaptive or unbounded-row moves on general inputs and assess
   their guarantees and practical cost.
2. Analyze the original EGMA initialization, move definitions and scoring once
   the full primary source and original implementation can be inspected.
3. Remove duplicate-word and two-homopolymer restrictions, or prove a useful
   general approximation guarantee for a specified refinement algorithm.
4. Treat affine run-gap scoring at arbitrary word lengths.

The manuscript deliberately makes no claim on these unresolved directions.

## Verification boundary

The source proof and statement correspondence were reviewed and independent
finite checks passed. Lean compilation, kernel checking, executed axiom audit,
Comparator, NanoDa and external Palomar submission were not run. Challenge holes
are intentional; library and Solution source proofs contain none.
