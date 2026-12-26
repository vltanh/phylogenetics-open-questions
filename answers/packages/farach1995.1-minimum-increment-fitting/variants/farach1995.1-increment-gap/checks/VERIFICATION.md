# Verification boundary

Mathematical status: complete resolution of the original decision question (previously answered in the literature). Independent proof audited by direct derivation of each inequality and explicit completeness table. All six Lean targets passed the pinned build and local axiom audits.

Lean declarations:
- `gap_soundness`: for the exact matrix encoded by `lower`, any rooted-overlap realization of error at most 4+δ with 0≤δ<1/8 gives a satisfying assignment. No assumed separation of false literals; derived by ultrametric overlap.
- `witness_table`: general same-/different-ray interval criterion.
- `witness_complete`: all concrete pair classes for the chosen satisfying assignment and pivots.
- `gap_characterization`: satisfiability iff explicit matrix feasibility at every budget 4+δ, 0≤δ<1/8, in the rooted-overlap model.
- `centered_interval`, `shift_gap`: exact scalar equivalence and positive-input transfer.

Independent Python implementation of the witness construction and interval table ran successfully: n=2: 112; n=3: 205,208; n=4: 6,160,048; total 6,365,368 pair intervals across all assignments and satisfied pivots. This is finite corroboration, not formal verification. The paper handles the tree-path interpretation and complexity argument.

The Challenge contains six intentional proof holes. The TeX manuscript rendered and the metadata passed v0.4 schema validation. Comparator and NanoDa validation remain pending.
