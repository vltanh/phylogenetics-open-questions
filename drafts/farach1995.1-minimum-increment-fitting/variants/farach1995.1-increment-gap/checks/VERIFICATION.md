# Verification boundary

Mathematical status: complete resolution of the original decision question (previously answered in the literature). Independent proof audited by direct derivation of each inequality and explicit completeness table. No Lean compilation or comparator execution claimed.

Lean declarations:
- `gap_soundness`: for the exact matrix encoded by `lower`, any rooted-overlap realization of error at most 4+δ with 0≤δ<1/8 gives a satisfying assignment. No assumed separation of false literals; derived by ultrametric overlap.
- `witness_table`: general same-/different-ray interval criterion.
- `witness_complete`: symbolic draft of all concrete pair classes for the chosen satisfying assignment and pivots.
- `gap_characterization`: satisfiability iff explicit matrix feasibility at every budget 4+δ, 0≤δ<1/8, in the rooted-overlap model.
- `centered_interval`, `shift_gap`: exact scalar equivalence and positive-input transfer.

Independent Python implementation of the witness construction and interval table ran successfully: n=2: 112; n=3: 205,208; n=4: 6,160,048; total 6,365,368 pair intervals across all assignments and satisfied pivots. This is finite corroboration, not formal verification. The paper handles the tree-path interpretation and complexity argument.

The source-level draft has no intended proof holes outside the Palomar Challenge file, but syntax, elaboration, axiom audit and Comparator remain untested. No claim of a machine-verified hardness theorem, or of submission to Palomar. The package uses the same lean-toolchain and directory conventions as the Fischer–Pott reference; generated PDF and lockfile are not included.
