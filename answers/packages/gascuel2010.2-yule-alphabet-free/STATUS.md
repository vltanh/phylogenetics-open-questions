# Status

- Catalogue ID: `gascuel2010.2`.
- Original general-model request: **Partial**. No sharp r-state transition or matching nonreconstruction theorem is claimed.
- Claimed scoped mathematical result: uniform-in-time sufficient correct-singleton Fitch bound for every finite-state generator, `lambda >= 36 max_i(-Q_ii)`.
- Exact combinatorial tests: 29,684 subset-event cases on alphabets 2 to 6. Exact polynomial/barrier cases: 101. The packaged ODE diagnostics cover symmetric models with 2, 3, and 4 states.
- Formalization: 10 independent Challenge/Solution finite/algebraic targets. All 10 targets compile and use only the standard axioms. The independent Challenge contains the intended placeholders. The stochastic branching generator, differentiability, scalar differential subsolution, and cooperative comparison are **not mechanized**. See COVERAGE.md.
- PDF: three-page Markdown-to-PDF manuscript, rendered and visually reviewed.
- Comparator, NanoDa, and external review remain pending.

**Unconditional-tree boundary:** the all-time bound averages over the Yule random number of leaves and shape at elapsed time. It does not hold as a claimed conditional statement for each number of tips or deterministic tree. Li 2011 Section 5.2 already gives symmetric multistate Yule ODEs; these are credited in the revised source audit.
