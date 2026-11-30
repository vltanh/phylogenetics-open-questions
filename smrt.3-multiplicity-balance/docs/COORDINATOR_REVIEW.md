# Coordinating review

Review date: 29 November 2026.

## Mathematical and model review

The coordinating agent independently checked the manuscript and all seven
substantive Lean modules, including the full exponential mismatch integral.
The principal consistency checks were:

- At terminal age `log 2` and pair-coalescence rate one, the two CFN decay
  rates give mismatches `3/8` and `11/24`, a difference of `1/12`.
  The cross-pair increment is at most `f/8`, so `f = TV/3` gives the stated
  wrong-pair margin at least `TV/24`.
- Equality of two pair profiles cancels the common positive locus length
  and anchor-species count. A third species then gives proportionality
  of every count row. The converse and explicit positive factorization
  retain all hypotheses used in the paper.
- The TV bound has an attained extremal profile, including the equality
  threshold and the case `D = gamma`.
- The literal all-individual composite has common triple-specific locus
  weights. It is distinct from maximizing separately for each individual
  triple. The reference code implements the former contraction and the
  binary closest-pair decoder, with classical BUILD for compatible triples.
- The probability bound assumes independence of whole loci only. Counts
  and weights are fixed; no independent-observation claim is made for
  reused individuals or sites sharing a genealogy.

The original SMRT discussion and the 2014 pooled-distance definition were
checked against primary sources. Targeted PR searches found related
`smrt.1` and `smrt.2` work but no prior `smrt.3` package. Novelty remains
a research judgment rather than an exhaustive literature certification.

## Verification performed

The coordinator reran the independent verifier successfully:

| Check | Cases |
| --- | ---: |
| Exact sharp TV scenarios | 1,000 |
| Exact count-profile designs | 729 |
| Exact rational physical reversal | 1 |
| Literal individual enumeration versus histogram tensors | 300 |
| Full-alignment pooling | 200 |
| Numerical two-rate MSC comparisons | 299 |
| Numerical independent-locus tail evaluations | 100 |

The source synchronizer passed for all **22 targets**, their contexts and
copied definitions. The library contains 51 theorem/lemma declarations.
The official Palomar v0.4 schema accepted the metadata. The Lean toolchain,
Mathlib manifest SHA and input revision match the project configuration.
Relevant integral, finite-sum, matrix-free probability and concentration
APIs were checked in the pinned Mathlib source.

The research agent visually inspected all nine rendered PDF pages. The
coordinator additionally inspected the first page and dense proof-map page.
The document has no unresolved references or overfull boxes.

The deterministic archive builder includes the manuscript, independent
Challenge/Solution, complete proof library, metadata, code, examples and
review records. `SUBMISSION_FILES.sha256` records every payload file;
`submission.zip.sha256` records the final archive. The publishing process
checks that the remote Git tree equals the reviewed local tree and that
the PR changes only this question directory.

## Precise remaining verification boundary

**No Lean compilation, kernel verification, runtime axiom audit, Comparator
or NanoDa execution was performed.** The proof is a source-reviewed draft.
Only the independent Challenge contains deliberate target holes. The
full MSC probability-space construction, CFN emission semantics, Python
execution semantics and classical BUILD correctness are the explicit
background boundaries recorded in `SCOPE.md`. No Palomar submission,
merge, original-author endorsement or human expert review is claimed.
