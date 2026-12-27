# Research and source review record

Initial agent review on November 29, 2026. Pinned verification on November 30, 2026.

## Selection

The coordinator checked the repository at main commit
`0960bcc7ac47dc7e28b8be676aaefecac5665507`, its existing question directories,
and the 100 most recent pull requests (numbers 5 through 104), including closed attempts.
No prior repository attempt at this question ID was found in that audit. Earlier evolutionary-model
attempts such as `neyman1971.1`, `susko2004.1`, and `schrempf2019.4` were excluded.
This audit does not establish exhaustive worldwide novelty.

The parallel batch prioritizes Cavender's 1978 sequential question, Waddell et al.'s 2009 posterior-edge
question, then Vera-Ruiz et al.'s 2014 alphabet-generalization question. An initial candidate,
`waddell2009.7`, was dropped after finding Arnold and Stadler's 2010 published arbitrary-tree
maximal-pairing algorithm. See the package's literature audit for the relevant primary sources.

## Proof review boundary

The proof sources were checked against the paper's explicit finite mathematical statements.
Definitions use the actual finite models and do not assume a desired conclusion as a model field.
The independent challenge copies the definitions, and its solution has identical target signatures.
The static synchronization script enforces these copies; it does not establish type correctness.

The exact computational checks are corroborating finite evidence. The project builds with pinned
Lean and Mathlib. Comparator accepted all five targets in the Lean default and NanoDa kernels.
The five substantive targets and their Solution counterparts use only `propext`,
`Classical.choice`, and `Quot.sound`. The Challenge contains five deliberate placeholders.
The proof modules and Solution contain zero admitted proofs.

All PDF pages were rendered and inspected for clipping, overflow, missing glyphs and layout issues.
The metadata validates against the included official `formalization.yaml` v0.4 schema. The archive
is reopened and compared byte-for-byte to its payload; SHA-256 manifests accompany it.

## Independent mathematical review

The coordinator checked the exact conditional likelihood factorization and normalized finite-fibre
size bound, the complete rank-one block classification, and both directions of the three-marker
SUBSET SUM encoding. Review added the concrete perturbation bounds and corrected the prescribed-
partition checker to use a single matrix pass, matching its stated quadratic arithmetic cost.
The exact checker was rerun on 14,004 partition instances, 732 reductions, a 20-state example, and
all 64 sequences across 15 conditional fibres.

The finite Lean targets cover the actual matrix and iid product likelihood, without requiring a
pre-assumed factorization certificate. Classical CTMC interpretation, total-probability averaging,
and SUBSET SUM NP-completeness are explicit background. The reduction's positive-rate and
arbitrary-closeness estimates are in the Lean source. Hardness concerns variable alphabet size;
fixed 20-state hardness, power superiority, and same-data post-selection validity are not claimed.
The exact conditional test applies to every fixed finite alphabet and an iid sequence pair.
The twenty-state reference check verifies the structural classification. The exact sampling
check enumerates a four-state, six-site example.
