# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/IndexSpectra/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/IndexSpectra/Challenge.lean) imports definitions and the [Solution](../lean/palomar/IndexSpectra/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `thm:attain` | [Main](../lean/IndexSpectra/Main.lean) | `admissible_realized` |
| `thm:main` | [Main](../lean/IndexSpectra/Main.lean) | `rogers_spectrum` |
| `thm:main` | [Main](../lean/IndexSpectra/Main.lean) | `symmetry_spectrum` |
| `cor:equal` | [Main](../lean/IndexSpectra/Main.lean) | `spectra_equal` |
| `cor:equal` | [Main](../lean/IndexSpectra/Main.lean) | `spectrum_card_equal` |
| `cor:intermediate` | [Main](../lean/IndexSpectra/Main.lean) | `intermediate_spectrum` |
| `lem:bits` | [Bits](../lean/IndexSpectra/Bits.lean) | `weight_even` |
| `lem:bits` | [Bits](../lean/IndexSpectra/Bits.lean) | `weight_odd` |
| `lem:bits` | [Bits](../lean/IndexSpectra/Bits.lean) | `weight_add_le` |
| `lem:bits` | [Bits](../lean/IndexSpectra/Bits.lean) | `weight_pos` |
| `lem:bits` | [Bits](../lean/IndexSpectra/Bits.lean) | `weight_le` |
| `lem:bits` | [Bits](../lean/IndexSpectra/Bits.lean) | `weight_lt` |
| `lem:bits` | [Bits](../lean/IndexSpectra/Bits.lean) | `weight_pow_two` |
| `lem:bits` | [Bits](../lean/IndexSpectra/Bits.lean) | `weight_two_powers` |
| `lem:bounds` | [Bounds](../lean/IndexSpectra/Bounds.lean) | `rogers_le_symmetry` |
| `lem:bounds` | [Bounds](../lean/IndexSpectra/Bounds.lean) | `weight_rogers` |
| `lem:bounds` | [Bounds](../lean/IndexSpectra/Bounds.lean) | `symmetry_upper` |
| `lem:bounds` | [Bounds](../lean/IndexSpectra/Bounds.lean) | `zero_power` |
| `lem:bounds` | [Bounds](../lean/IndexSpectra/Bounds.lean) | `zeros_same_shape` |
| `lem:bounds` | [Bounds](../lean/IndexSpectra/Bounds.lean) | `zero_symmetry` |
| `lem:one` | [Bounds](../lean/IndexSpectra/Bounds.lean) | `one_weight_two` |
| `lem:one` | [Bounds](../lean/IndexSpectra/Bounds.lean) | `one_symmetry_weight_two` |
| `lem:admissible` | [Bounds](../lean/IndexSpectra/Bounds.lean) | `rogers_admissible` |
| `lem:admissible` | [Bounds](../lean/IndexSpectra/Bounds.lean) | `symmetry_admissible` |
| `lem:moves` | [Construct](../lean/IndexSpectra/Construct.lean) | `shape_inflate` |
| `lem:moves` | [Construct](../lean/IndexSpectra/Construct.lean) | `double_fits` |
| `lem:moves` | [Construct](../lean/IndexSpectra/Construct.lean) | `join_fits` |
| `lem:moves` | [Construct](../lean/IndexSpectra/Construct.lean) | `attach_fits` |
| `thm:build` | [Main](../lean/IndexSpectra/Main.lean) | `build_correct` |
| `cor:witness` | [Count](../lean/IndexSpectra/Count.lean) | `witness_iff` |
| `cor:witness` | [Count](../lean/IndexSpectra/Count.lean) | `reject_iff` |
| `lem:prefix` | [Count](../lean/IndexSpectra/Count.lean) | `prefix_length` |
| `thm:count` | [Count](../lean/IndexSpectra/Count.lean) | `spectrum_count` |

Lean verifies the shape comparison under cherry expansion, structural bounds, exact construction, rejection criterion, intermediate spectra and value count. The implementation uses the standard library and represents unordered trees by allowing swaps at every fork.
