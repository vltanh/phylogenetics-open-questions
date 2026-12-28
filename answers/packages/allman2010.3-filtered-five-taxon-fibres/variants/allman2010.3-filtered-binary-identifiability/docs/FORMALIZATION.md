# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/FilteredBinary/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/FilteredBinary/Challenge.lean) imports definitions and the [Solution](../lean/palomar/FilteredBinary/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `contrasts` | [GenericSymmetry](../lean/FilteredBinary/GenericSymmetry.lean) | `genericMass_complement` |
| `contrasts` | [GenericSymmetry](../lean/FilteredBinary/GenericSymmetry.lean) | `left_cherry_contrast` |
| `contrasts` | [GenericSymmetry](../lean/FilteredBinary/GenericSymmetry.lean) | `right_cherry_contrast` |
| `contrasts` | [GenericSymmetry](../lean/FilteredBinary/GenericSymmetry.lean) | `left_cherry_identified` |
| `contrasts` | [GenericSymmetry](../lean/FilteredBinary/GenericSymmetry.lean) | `right_cherry_identified` |
| `contrasts` | [GenericSymmetry](../lean/FilteredBinary/GenericSymmetry.lean) | `symmetry_preserved` |
| `coordinates` | [SingleModel](../lean/FilteredBinary/SingleModel.lean) | `single_coordinates_admissible` |
| `coordinates` | [SingleModel](../lean/FilteredBinary/SingleModel.lean) | `single_realize_valid` |
| `coordinates` | [SingleModel](../lean/FilteredBinary/SingleModel.lean) | `single_coordinates_realize` |
| `coordinates` | [SingleModel](../lean/FilteredBinary/SingleModel.lean) | `single_realize_coordinates` |
| `probabilities` | [SingleModel](../lean/FilteredBinary/SingleModel.lean) | `single_pairMass_formula` |
| `probabilities` | [SingleModel](../lean/FilteredBinary/SingleModel.lean) | `single_observation_formula` |
| `probabilities` | [SingleModel](../lean/FilteredBinary/SingleModel.lean) | `single_weight_pos` |
| `fiber` | [SingleFiber](../lean/FilteredBinary/SingleFiber.lean) | `single_exact_fiber` |
| `fiber` | [SingleMain](../lean/FilteredBinary/SingleMain.lean) | `single_generic_exact_fiber` |
| `fiber` | [SingleFiber](../lean/FilteredBinary/SingleFiber.lean) | `single_fiber_x_injective` |
| `recovery` | [SingleFiber](../lean/FilteredBinary/SingleFiber.lean) | `single_compatible_chart_iff` |
| `recovery` | [SingleFiber](../lean/FilteredBinary/SingleFiber.lean) | `single_compatibility_relation` |
| `recovery` | [SingleFiber](../lean/FilteredBinary/SingleFiber.lean) | `single_recover_X` |
| `recovery` | [SingleFiber](../lean/FilteredBinary/SingleFiber.lean) | `single_nondegenerate_injective` |
| `interval` | [SingleFiber](../lean/FilteredBinary/SingleFiber.lean) | `single_degenerate_compatible` |
| `interval` | [SingleInterval](../lean/FilteredBinary/SingleInterval.lean) | `single_positive_dimensional_fiber` |
| `globalinterval` | [SingleDomain](../lean/FilteredBinary/SingleDomain.lean) | `single_fiber_admissible_iff_affine` |
| `globalinterval` | [SingleDomain](../lean/FilteredBinary/SingleDomain.lean) | `single_fiber_domain_isOpen` |
| `globalinterval` | [SingleDomain](../lean/FilteredBinary/SingleDomain.lean) | `single_fiber_domain_nonempty` |
| `globalinterval` | [SingleDomain](../lean/FilteredBinary/SingleDomain.lean) | `single_fiber_domain_bounds` |
| `globalinterval` | [SingleDomain](../lean/FilteredBinary/SingleDomain.lean) | `single_fiber_domain_interpolation` |
| `classification` | [SingleFiber](../lean/FilteredBinary/SingleFiber.lean) | `single_determinant_factor` |
| `classification` | [SingleReflection](../lean/FilteredBinary/SingleReflection.lean) | `cherry_exception_classification` |
| `classification` | [SingleReflection](../lean/FilteredBinary/SingleReflection.lean) | `single_right_exact_fiber` |
| `double` | [Model](../lean/FilteredBinary/Model.lean) | `pairMass_formula` |
| `double` | [Model](../lean/FilteredBinary/Model.lean) | `coordinates_admissible` |
| `double` | [Model](../lean/FilteredBinary/Model.lean) | `realize_valid` |
| `double` | [Model](../lean/FilteredBinary/Model.lean) | `coordinates_realize` |
| `double` | [Model](../lean/FilteredBinary/Model.lean) | `realize_coordinates` |
| `double` | [Model](../lean/FilteredBinary/Model.lean) | `observation_formula` |
| `double` | [Fiber](../lean/FilteredBinary/Fiber.lean) | `exact_fiber` |
| `double` | [Domain](../lean/FilteredBinary/Domain.lean) | `fiber_admissible_iff` |
| `double` | [Fiber](../lean/FilteredBinary/Fiber.lean) | `positive_dimensional_fiber` |
| `double` | [GenericSymmetry](../lean/FilteredBinary/GenericSymmetry.lean) | `generic_exact_fiber` |
| `split` | [Rooted](../lean/FilteredBinary/Rooted.lean) | `balanced_iff` |
| `split` | [Rooted](../lean/FilteredBinary/Rooted.lean) | `root_split_unique` |
| `split` | [Rooted](../lean/FilteredBinary/Rooted.lean) | `rooted_clock_iff` |
| `clocktest` | [ClockTest](../lean/FilteredBinary/ClockTest.lean) | `clock_test` |
| `clocktest` | [ClockTest](../lean/FilteredBinary/ClockTest.lean) | `pendant_clock` |
| `clockunique` | [ClockUnique](../lean/FilteredBinary/ClockUnique.lean) | `side_clock_unique` |
| `clockunique` | [ClockUnique](../lean/FilteredBinary/ClockUnique.lean) | `middle_clock_unique` |
| `clockray` | [ClockRay](../lean/FilteredBinary/ClockRay.lean) | `clock_ray` |
| `clockray` | [ClockRay](../lean/FilteredBinary/ClockRay.lean) | `clock_ray_realization` |
| `clockray` | [ClockCount](../lean/FilteredBinary/ClockCount.lean) | `flat_clock_fiber` |
| `clockray` | [Rooted](../lean/FilteredBinary/Rooted.lean) | `clock_continuum` |
| `clockcount` | [ClockCount](../lean/FilteredBinary/ClockCount.lean) | `clock_at_most_two` |
| `clockcount` | [ClockCount](../lean/FilteredBinary/ClockCount.lean) | `clock_two_placements` |

Lean starts with the binary Markov sum and checks the positive fiber, the determinant in both orientations, the affine bounds, positive root splits, the clock tests, the ray and the sharp finite bound. The interpretation of path products, the enumeration of pendant outgroups, hidden-state permutations and the inverse program are outside Lean.
