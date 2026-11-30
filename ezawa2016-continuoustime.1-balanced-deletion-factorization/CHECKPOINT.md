# Checkpoint

**Status: Partial.** The fixed-ancestor counterexample branch is established in the displayed deletion family; arbitrary-indel and all-ancestor necessity remain open.

## Established

- Necessary and sufficient outgoing/incoming balance equations for the independent-deletion real-time forward law, for every number of sites.
- An exact two-profile generator certificate and reference implementation.
- Direct differentiation, triangular uniqueness, probability normalization, and the source's exact isolated-history factorization.
- Complete classification of all balanced three-site arrays and minimality within the balanced class.
- A continuum of nonlocal examples with strictly positive allowed rates, plus a concrete condition-(i) witness.
- The smaller-ancestor forward solution and an exact positive factorization gap.
- Exact factorial history-weight sums, with a two-order witness explaining cancellation.
- Five-page paper, matching uncompiled Lean source, independent 22-target Palomar interfaces, pinned dependencies, official v0.4 metadata, and exact computational checks.

## Remaining questions

1. Does a suitable version of Ezawa's locality conditions become necessary when the isolated-history factorization must hold uniformly for all ancestral states?
2. Which additional phenomena occur with insertions, compound deletions, non-immutable anchors, or nontrivial tree likelihoods?
3. Can the restricted balance criterion be exploited in biologically useful inference, rather than merely certifying an explicitly supplied finite generator?
4. Can the full affine geometry of the adjacent-rank transportation constraints give a useful general classification of contextual ambiguity? Exact dimension diagnostics are included, but no dimension theorem is claimed here.

The proof draft still needs Lean elaboration/kernel checking, Comparator/NanoDa execution, and independent human review. None was requested or represented as completed. Prior-work screening found no matching indel result; a specialist literature review could still change the priority assessment.

## Timeboxed alternatives

`zhai2017.2`, `zhai2017.7`, and `maiolo2018.1` were excluded because earlier repository attempts exist. `demaio2021.3` was excluded after finding the relevant insertion-to-deletion transition in Holmes 2020. These are audit conclusions, not additional claimed results or separate submission questions.
