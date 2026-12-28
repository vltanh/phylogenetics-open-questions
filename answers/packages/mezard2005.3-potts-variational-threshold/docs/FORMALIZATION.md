# Lean coverage

The [finite trial proofs](../lean/PottsVariational/Results.lean) verify consistency and full support in the rare-posterior construction and prove that finite negative complexity persists as the channel eigenvalue increases. The [entropy proof](../lean/PottsVariational/Contraction.lean) converts a negative discriminant to a uniform strict contraction ratio by a second-derivative comparison, including the endpoint at probability one. The [five-state witness](../lean/PottsVariational/Witness.lean) verifies the exact complexity interval by finite enumeration and rigorous logarithm bounds, and carries the contraction at eigenvalue $67/100$.

The manuscript applies the published Sly and Gu–Polyanskiy theorems to place the reconstruction threshold. Its small-mass limits, unique coefficient root, color-invariant variant and further finite reversals are mathematical and exact-executable results.

Run `lake build` and `lake env lean scripts/Audit.lean` in the Lean project. The Challenge supplies Comparator's statements, and the Solution imports the canonical proofs.
