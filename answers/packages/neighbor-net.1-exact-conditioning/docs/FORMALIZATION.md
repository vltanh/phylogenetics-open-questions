# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/NeighborConditioning/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/NeighborConditioning/Challenge.lean) imports Mathlib and states its own definitions. The [Solution](../lean/palomar/NeighborConditioning/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `thm:inverse` | [Core](../lean/NeighborConditioning/Core.lean) | `splitDistance_is_separation` |
| `thm:inverse` | [Core](../lean/NeighborConditioning/Core.lean) | `B_eq_mixed_basis` |
| `thm:inverse` | [Core](../lean/NeighborConditioning/Core.lean) | `B_mul_A` |
| `thm:inverse` | [Core](../lean/NeighborConditioning/Core.lean) | `A_mul_B` |
| `thm:inverse` | [Core](../lean/NeighborConditioning/Core.lean) | `realB_mul_realA` |
| `thm:inverse` | [Core](../lean/NeighborConditioning/Core.lean) | `realA_mul_realB` |
| `thm:spectrum` | [Spectral](../lean/NeighborConditioning/Spectral.lean) | `secondCompound_mul` |
| `thm:spectrum` | [Spectral](../lean/NeighborConditioning/Spectral.lean) | `B_diagonalization` |
| `thm:spectrum` | [Spectral](../lean/NeighborConditioning/Spectral.lean) | `A_diagonalization` |
| `thm:spectrum` | [Spectral](../lean/NeighborConditioning/Spectral.lean) | `complete_singular_diagonalization` |
| `cor:conditioning` | [Spectral](../lean/NeighborConditioning/Spectral.lean) | `norm_A_exact` |
| `cor:conditioning` | [Spectral](../lean/NeighborConditioning/Spectral.lean) | `norm_B_exact_even` |
| `cor:conditioning` | [Spectral](../lean/NeighborConditioning/Spectral.lean) | `norm_B_exact_odd` |
| `cor:conditioning` | [Spectral](../lean/NeighborConditioning/Spectral.lean) | `conditionNumber_even` |
| `cor:conditioning` | [Spectral](../lean/NeighborConditioning/Spectral.lean) | `conditionNumber_odd` |
| `prop:certificates` | [Certificates](../lean/NeighborConditioning/Certificates.lean) | `Certificates.primal_dual_identity` |
| `prop:certificates` | [Certificates](../lean/NeighborConditioning/Certificates.lean) | `Certificates.weak_duality` |
| `prop:certificates` | [Certificates](../lean/NeighborConditioning/Certificates.lean) | `Certificates.kkt_optimal` |
| `prop:certificates` | [Certificates](../lean/NeighborConditioning/Certificates.lean) | `Certificates.objective_gap_bound` |
| `prop:certificates` | [Certificates](../lean/NeighborConditioning/Certificates.lean) | `Certificates.fitted_error_certificate` |
| `prop:certificates` | [Certificates](../lean/NeighborConditioning/Certificates.lean) | `Certificates.coefficient_error_certificate` |
| `prop:certificates` | [Certificates](../lean/NeighborConditioning/Certificates.lean) | `Certificates.dual_error_certificate` |
| `prop:certificates` | [Certificates](../lean/NeighborConditioning/Certificates.lean) | `Certificates.safe_screen` |
| `cor:circular` | [Certificates](../lean/NeighborConditioning/Certificates.lean) | `Certificates.circular_dual_feasible` |
| `prop:stability` | [Certificates](../lean/NeighborConditioning/Certificates.lean) | `Certificates.fitted_nonexpansive` |
| `prop:stability` | [Certificates](../lean/NeighborConditioning/Certificates.lean) | `Certificates.coefficient_stability` |
| `cor:circular` | [Certificates](../lean/NeighborConditioning/Certificates.lean) | `Certificates.circular_inverse_energy` |
| `cor:circular` | [Certificates](../lean/NeighborConditioning/Certificates.lean) | `Certificates.circular_lower_energy` |
| `cor:circular` | [Certificates](../lean/NeighborConditioning/Certificates.lean) | `Certificates.circular_coefficient_error` |
| `prop:stability` | [Certificates](../lean/NeighborConditioning/Certificates.lean) | `Certificates.circular_coefficient_stability` |
| `prop:existence` | [Blocks](../lean/NeighborConditioning/Blocks.lean) | `Certificates.loss_min_kkt` |
| `prop:existence` | [Blocks](../lean/NeighborConditioning/Blocks.lean) | `Certificates.inverse_kkt_exists` |
| `prop:positive` | [Blocks](../lean/NeighborConditioning/Blocks.lean) | `Certificates.safe_positive` |
| `lem:recover` | [Blocks](../lean/NeighborConditioning/Blocks.lean) | `Certificates.recover_gradient` |
| `lem:recover` | [Blocks](../lean/NeighborConditioning/Blocks.lean) | `Certificates.recover_injective` |
| `lem:unique` | [Blocks](../lean/NeighborConditioning/Blocks.lean) | `Certificates.restricted_unique` |
| `lem:assembly` | [Blocks](../lean/NeighborConditioning/Blocks.lean) | `Certificates.assemble_blocks` |
| `thm:recovery` | [Blocks](../lean/NeighborConditioning/Blocks.lean) | `Certificates.screened_recovery` |
| `lem:faces` | [Blocks](../lean/NeighborConditioning/Blocks.lean) | `Certificates.face_unique` |
| `lem:faces` | [Blocks](../lean/NeighborConditioning/Blocks.lean) | `Certificates.exact_face_exists` |

Lean proves the inverse, singular diagonalization, norms, condition numbers, existence and optimality, stability, both screens, signed elimination conditions, face existence and uniqueness, block assembly and exact recovery. The manuscript derives the sparse Gram construction, Schur elimination and arithmetic costs. The rational code and floating point experiments are separate executable checks.
