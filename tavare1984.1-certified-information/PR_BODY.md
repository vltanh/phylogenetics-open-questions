## Partial: `tavare1984.1`

This question asks how much information about the mutation parameter is gained by jointly observing the numbers of segregating sites and distinct alleles. The directory adds an exact-rational calculation with a rigorous finite-truncation certificate for expected Fisher information, for arbitrary finite sample size and positive rational theta in the constant-population Kingman model without recombination. It also proves an explicit strictly positive gain over sites alone for three samples at every positive theta.

### Published partial answer found

Griffiths (1982) already gave the joint law. Griffiths and Tavaré (1996), equation (9) and Table 2, gave the count recurrence and numerical likelihood/observed-information comparisons: <https://doi.org/10.1016/0895-7177(96)00046-5>. This substantially partially answers the original question. The recurrence is credited prior work. The proposed contribution here is a certified arbitrary-precision **expected** information calculation and a quantitative three-sample witness. Novelty remains subject to specialist review.

### Contents

- Draft paper and rendered PDF.
- Complete Lean proof-source drafts, plus independent Challenge/Solution and strict Comparator/NanoDa configuration following `fischer2025-perfect.3-fixing-taxon-extremum`.
- Exact-rational calculator, independent labelled-event and geometric-convolution checks, metadata, source audit, and deterministic Palomar handoff archive.

The same explicit error bound certifies joint information, sites-only information, and their difference. The table costs `O((M+1)n^3)` rational operations and `O(n^3)` rational working entries. The paper identifies precisely which probability-law facts are cited background and which recurrence properties the Lean source proves.

### Verification and limits

Executed Python checks: 60 labelled-history rows, 285 geometric-convolution rows, 1,368 score brackets, 90 finite-tail checks, and seven exact three-sample identities; source synchronization, metadata validation, archive audit, and PDF review are recorded. Compilation was skipped, as permitted by the requested workflow; no kernel, Comparator, NanoDa, Palomar-submission, or acceptance claim is made.

Repository main/history/branches and all-state PR searches found no previous attempt for `tavare1984.1` before this work. Full literature/search notes are in `SOURCES.md`.

**Mark/label: Partial.** Uniform strictness for every sample size, sharp parameter asymptotics, and variable-demography extensions remain open in this package. This PR changes one question directory only.
