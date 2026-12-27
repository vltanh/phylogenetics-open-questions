# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

Lean proves the weak-ultrametric clamp, coordinate selection and chain bounds, spectral projection certificate, scalar ray inequality and the cutoff minimization theorem for finite nonempty clades satisfying the path identity. The paper constructs the support tree, spectral map and event selections, uses the cited CAT(0) geometry and translates the clade objective back to metric distance. The algorithm, uniqueness of the schedule and bit complexity are manuscript arguments. The metric counts a moving sampled ancestor and its attachment as separate coordinates, with an external time origin. The zero-date slice embeds ordinary t-space. General efficient geodesics and means remain open, even though both projection problems admit efficient algorithms.

## Argument

The matrix proof separates the diagonal and off-diagonal squares and uses spectral injectivity. For adjustable dates, charge_bound bounds the excess discount for each clade. Summing and using the ancestral path bound proves level_nested. A left limit of minimizers gives a schedule in cut_schedule. The indicator integrals in loss_integral establish the exact loss formula. The combined joint_minimum theorem instantiates the schedule with actual minima over descendant labels.

## Exact tests

`checks/verify.py` compares MRCA matrices, cutoff partitions, joint coordinate selections, spectral projectors and leaf-ray distances using rational arithmetic. For the adjustable-date solver, it enumerates every label subset on small trees at event times, fitted dates and intermediate cutoffs. It compares the resulting loss to the independent distance from the supporting tree. The cases include coincident fitted dates, zero ages and a change of topology.

The [record](exact-checks.json) is produced by `python checks/verify.py`.
