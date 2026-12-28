# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/IndelProfile/comparator.json`

Lean proves the TKF91 recurrence and score results and the TKF92 profile inequalities for finite distributions of pairings with the prescribed probability of singleton fragments and no indels. It derives the substitution expansion and the likelihood lower bound. The paper identifies these distributions from the continuous-time model and interprets the suprema.
