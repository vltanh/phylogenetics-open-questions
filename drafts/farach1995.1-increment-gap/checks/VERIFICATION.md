# Verification boundary

Mathematical status: complete resolution of the original decision question (previously answered in the literature). Independent proof audited by direct derivation of each inequality and explicit completeness table. No Lean compilation or comparator execution claimed.

Lean declarations:
- `gap_soundness`: for the exact matrix encoded by `lower`, any rooted-overlap realization of error at most 4+δ with 0≤δ<1/8 gives a satisfying assignment. No assumed separation of false literals; derived by ultrametric overlap.
- `witness_table`: the star realization fits if its same-/different-ray distance intervals hold. The concrete per-pair table proof is in the manuscript and a finite independent check is supplied, not a Lean proof of that instantiation.
- `centered_interval`, `shift_gap`: exact scalar equivalence and positive-input transfer.

The source-level draft has no intended proof holes outside the Palomar Challenge file, but syntax, elaboration, axiom audit and Comparator remain untested. No claim of a machine-verified hardness theorem, or of submission to Palomar. The package uses the same lean-toolchain and directory conventions as the Fischer–Pott reference; generated PDF and lockfile are not included.
