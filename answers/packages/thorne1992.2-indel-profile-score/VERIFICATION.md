# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Lean proves the TKF91 recurrence and score results and the TKF92 profile inequalities for finite distributions of pairings with the prescribed probability of singleton fragments and no indels. It derives the substitution expansion and the likelihood lower bound. The paper identifies these distributions from the continuous-time model and interprets the suprema.

The independent checker sums the positive ancestor families over fragment lengths and descendant cuts. At zero continuation it compares with the signed TKF91 recurrence. It tests the scaling law, the one-row marginal, the score cancellation, the empirical contrast and the finite witness.

For the TKF92 example the checker uses rational decay 16999/17000 and survival equal to its seventeenth power. This gives an exact rational example close to the rate point in Theorem 7. Dividing by the common pooled letter product gives approximately 5.05791 at the pooled frequencies and 5.17660 at the shifted ones with the other parameters fixed. The global comparison uses the analytic bound at deletion rate times branch duration 1/1000. It does not depend on numerical optimization.

The source synchronizer compares Challenge statements, Solution proofs, comparator targets and audit commands. The package check validates the v0.4 metadata, compares the theorem map to the comparator targets, verifies pinned dependency revisions and reproduces the archive byte for byte.
