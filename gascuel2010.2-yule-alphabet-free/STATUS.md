# Status

- Catalogue ID: `gascuel2010.2`.
- Original general-model request: **Partial**. No sharp r-state transition or matching nonreconstruction theorem is claimed.
- Claimed scoped mathematical result: uniform-in-time sufficient correct-singleton Fitch bound for every finite-state generator, `lambda >= 36 max_i(-Q_ii)`.
- Exact combinatorial tests: 29,684 subset-event cases on alphabets 2 to 6. Exact polynomial/barrier cases: 101. Full ODE diagnostics: three symmetric alphabets (2,3,4) and an additional nonsymmetric example in the research workbook.
- Formalization: 10 independent Challenge/Solution finite/algebraic targets. Uncompiled source-reviewed draft; no admissions outside deliberate Challenge placeholders. The stochastic branching generator, differentiability, scalar differential subsolution, and cooperative comparison are **not mechanized**. See COVERAGE.md.
- PDF: three-page Markdown-to-PDF manuscript, rendered and visually reviewed.
- No Lean compilation, kernel replay, Comparator, NanoDa, external Palomar submission, or peer-review acceptance is claimed.

**Unconditional-tree boundary:** the all-time bound averages over the Yule random number of leaves and shape at elapsed time. It does not hold as a claimed conditional statement for each number of tips or deterministic tree. Li 2011 Section 5.2 already gives symmetric multistate Yule ODEs; these are credited in the revised source audit.
