# VoteWeights

Run `lake build` with the pinned toolchain and dependencies, then
`lake env lean scripts/Audit.lean`. The audit checks every declaration of
the proof library and Solution, including private lemmas, for dependence
on axioms outside `propext`, `Quot.sound` and `Classical.choice`.

The separate Challenge imports the definitions and leaves proof obligations
to the solver. Solution imports the proof library. The comparison targets
are in [comparator.json](palomar/VoteWeights/comparator.json).
[formalization.yaml](palomar/VoteWeights/formalization.yaml) maps them to the paper.

`Calibration` proves identification and conditional decision optimality.
`Phase` treats the possibility of exact WCC recovery and the recovery
probability of any deterministic choice of legal output. Its graph has
the same fragment sizes in each block. `Chain` realizes the bridge votes
by clusterings. `SelectionWalk` proves the exact change of sign in the
comparison. `Marginal` bounds per-bridge accuracy and proves the asymptotic
ratio to following the better voter. Sampling error for general calibration
moments and performance on empirical networks lie outside these targets.
